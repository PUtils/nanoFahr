(* Runs the specification itself on test vectors, printing the same line as
   tests/harness.h. Reads: mem_size fuel granted_mask modules hexcode. *)

open Nanofahr

(* The extraction brings CompCert's modules of the same names. *)
module Int64 = Stdlib.Int64
module List = Stdlib.List
module String = Stdlib.String
module Bytes = Stdlib.Bytes
module Array = Stdlib.Array
module Char = Stdlib.Char

let rec pos_of_int64 n =
  if n = 1L then XH
  else if Int64.logand n 1L = 1L then XI (pos_of_int64 (Int64.shift_right_logical n 1))
  else XO (pos_of_int64 (Int64.shift_right_logical n 1))

(* Reads n as unsigned, because pos_of_int64 shifts logically. *)
let z_of_int64 n = if n = 0L then Z0 else Zpos (pos_of_int64 n)

let rec bits_of_pos = function
  | XH -> 1
  | XO p | XI p -> 1 + bits_of_pos p

let rec int64_of_pos = function
  | XH -> 1L
  | XO p -> Int64.shift_left (int64_of_pos p) 1
  | XI p -> Int64.logor (Int64.shift_left (int64_of_pos p) 1) 1L

(* Refuses anything outside 0 to 2^64-1 rather than printing a truncated value,
   which would hide a range error in the specification. *)
let int64_of_z = function
  | Z0 -> 0L
  | Zpos p when bits_of_pos p <= 64 -> int64_of_pos p
  | _ -> failwith "specification produced a value outside 64 bits"

let z_of_int n = z_of_int64 (Int64.of_int n)
let byte_table = Array.init 256 z_of_int
let int_of_z z = Int64.to_int (int64_of_z z)

let status_line = function
  | Running -> (0, 0L)
  | Halted c -> (1, int64_of_z c)
  | Trapped BadPc -> (2, 0L)
  | Trapped Illegal -> (3, 0L)
  | Trapped MemFault -> (4, 0L)
  | Trapped DivZero -> (5, 0L)
  | Trapped BadCap -> (6, 0L)
  | OutOfFuel -> (7, 0L)
  | Trapped IoTooLarge -> (8, 0L)
  | Trapped HostFault -> (9, 0L)

(* The same test host as tests/harness.h. The world is an integer. *)
let test_host cap a0 a1 world =
  let w = int64_of_z world in
  let open Int64 in
  let ret =
    add (add (add (int64_of_z a0) (mul 3L (int64_of_z a1))) w) (int64_of_z cap)
  in
  (z_of_int64 ret, z_of_int64 (add w 1L))

(* The same test byte host as tests/harness.h. *)
let lying_cap = 7L

let test_host_io cap arg input limit world =
  let w = int64_of_z world in
  let open Int64 in
  let len = of_int (List.length input) in
  let lim = int64_of_z limit in
  let ret =
    add (add (add (int64_of_z arg) (mul 3L len)) w) (int64_of_z cap)
  in
  let out =
    if int64_of_z cap = lying_cap then List.init (to_int lim + 1) (fun _ -> Z0)
    else
      List.filteri (fun i _ -> of_int i < lim) input
      |> List.map (fun b -> z_of_int (to_int (rem (add (int64_of_z b) 1L) 256L)))
  in
  (((z_of_int64 ret, out), z_of_int64 (add w 1L)))

let test_hosts = { h_word = test_host; h_bytes = test_host_io }

let io_cap_for_tests = 32

let parse_hex s =
  if s = "-" then Bytes.empty
  else
    Bytes.init (String.length s / 2) (fun i ->
        Char.chr (int_of_string ("0x" ^ String.sub s (2 * i) 2)))

(* regs and mem are closures that grow with every write, so each read would slow
   down with the length of the run. This replaces them with arrays holding the same
   values. An out-of-range index raises, which would expose a specification that
   reads outside the block rather than quietly answering zero. *)
let flatten_regs s =
  let a = Array.init 16 (fun r -> s.regs (z_of_int r)) in
  { s with regs = (fun x -> a.(int_of_z x)) }

let flatten_mem size s =
  let a = Array.init size (fun x -> s.mem (z_of_int x)) in
  { s with mem = (fun x -> a.(int_of_z x)) }

let parse_prog mem_size mask mods hex =
  let code = parse_hex hex in
  {
    code_byte = (fun i -> byte_table.(Char.code (Bytes.get code (int_of_z i))));
    code_len = z_of_int (Bytes.length code / 8);
    mem_size = z_of_int64 mem_size;
    granted =
      (fun c ->
        let k = int64_of_z c in
        Int64.unsigned_compare k 64L < 0
        && Int64.logand (Int64.shift_right_logical mask (Int64.to_int k)) 1L = 1L);
    io_cap = z_of_int io_cap_for_tests;
    modules = z_of_int64 mods;
  }

let initial_state mem_size fuel =
  {
    regs = (fun _ -> Z0);
    mem =
      (fun x ->
        if Int64.unsigned_compare (int64_of_z x) mem_size < 0 then Z0
        else failwith "read outside memory");
    pc = Z0;
    fuel = z_of_int64 fuel;
    stat = Running;
  }

let hash_of s size =
  let hash = ref 0xcbf29ce484222325L in
  for j = 0 to size - 1 do
    let b = int64_of_z (s.mem (z_of_int j)) in
    hash := Int64.mul (Int64.logxor !hash b) 1099511628211L
  done;
  !hash

(* Multi-instance mode: the line format and output are in tests/nf_sys_run.c. *)
let run_system line =
  match String.split_on_char ';' line with
  | [] -> failwith "empty system"
  | sched :: parts ->
      let parsed =
        List.map (fun p -> Scanf.sscanf p "%Lu %Lu %Lu %Lu %s" (fun m f k o h -> (m, f, k, o, h))) parts
      in
      let insts = Array.of_list parsed in
      let n = Array.length insts in
      let progs = Array.map (fun (m, _, k, o, h) -> parse_prog m k o h) insts in
      let states = Array.map (fun (m, f, _, _, _) -> initial_state m f) insts in
      let w = ref Z0 in
      List.iteri
        (fun t tok ->
          let i = int_of_string tok in
          let ss', w' =
            sys_step ops test_hosts
              (fun j -> progs.(int_of_z j))
              (fun j -> states.(int_of_z j))
              !w (z_of_int i)
          in
          (* sys_step answers for every instance: read them all back, so a step that
             disturbed a neighbour would show. *)
          for j = 0 to n - 1 do
            let s = flatten_regs (ss' (z_of_int j)) in
            let (m, _, _, _, _) = insts.(j) in
            states.(j) <-
              (if t land 127 = 127 then flatten_mem (Int64.to_int m) s else s)
          done;
          w := w')
        (String.split_on_char ',' sched);
      Array.iteri
        (fun j s ->
          let st, halt = status_line s.stat in
          let (m, _, _, _, _) = insts.(j) in
          Printf.printf "%d %Lu %Lu %Lu" st halt (int64_of_z s.pc) (int64_of_z s.fuel);
          for r = 0 to 15 do
            Printf.printf " %Lu" (int64_of_z (s.regs (z_of_int r)))
          done;
          Printf.printf " %Lu\n" (hash_of s (Int64.to_int m)))
        states;
      Printf.printf "%Lu\n" (int64_of_z !w)

(* Loader mode: the line format and output are in tests/nf_file_run.c. *)
let error_code = function
  | Truncated -> 1 | BadMagic -> 2 | BadVersion -> 3 | TooLarge -> 4
  | BadData -> 5 | BadLength -> 6 | BadCaps -> 7 | BadModules -> 9

let bytes_of_hex hex =
  List.init (String.length hex / 2) (fun i ->
      z_of_int (int_of_string ("0x" ^ String.sub hex (2 * i) 2)))

let run_file line =
  Scanf.sscanf line "%Lu %Lu %Lu %Lu %Lu %s %s" (fun mc mm mi mk ao allow_hex file_hex ->
      let lim = { max_code = z_of_int64 mc; max_mem = z_of_int64 mm;
                  max_io = z_of_int64 mi; max_caps = z_of_int64 mk;
                  allow_modules = z_of_int64 ao } in
      let hex s = if s = "-" then "" else s in
      let f = bytes_of_hex (hex file_hex) in
      let allow = bytes_of_hex (hex allow_hex) in
      match parse lim f with
      | Rejected e -> Printf.printf "%d\n" (error_code e)
      | Accepted i ->
          let v = int64_of_z in
          Printf.printf "0 %Lu %Lu %Lu %Lu %Lu %Lu %Lu %Lu" (v i.i_code_len) (v i.i_mem_size)
            (v i.i_io_cap) (v i.i_cap_count) (v i.i_data_len) (v (code_off i)) (v (data_off i)) (v i.i_modules);
          if grant_ok allow f i then (
            print_string " 0 ";
            if allow = [] then print_string "-"
            else List.iteri (fun c _ ->
                print_string (if requested f i (z_of_int c) then "01" else "00")) allow)
          else print_string " 8 -";
          print_string " ";
          let m = Int64.to_int (v i.i_mem_size) in
          if m = 0 then print_string "-"
          else for x = 0 to m - 1 do
            Printf.printf "%02Lx" (v (load_mem f i (z_of_int x)))
          done;
          print_newline ())

let () =
  if Array.length Sys.argv > 1 && Sys.argv.(1) = "--file" then (
    try
      while true do
        run_file (input_line stdin)
      done
    with End_of_file -> exit 0);
  if Array.length Sys.argv > 1 && Sys.argv.(1) = "--sys" then (
    try
      while true do
        run_system (input_line stdin)
      done
    with End_of_file -> exit 0);
  try
    while true do
      let line = input_line stdin in
      Scanf.sscanf line "%Lu %Lu %Lu %Lu %s" (fun mem_size fuel mask mods hex ->
          (* The same threshold as SPARSE_ABOVE in tests/nf_run.c. *)
          let sparse = Int64.unsigned_compare mem_size 16777216L > 0 in
          let size = if sparse then 0 else Int64.to_int mem_size in
          let prog = parse_prog mem_size mask mods hex in
          let rec go n s w =
            match s.stat with
            | Running ->
                let s', w' = step ops test_hosts prog s w in
                let s' = flatten_regs s' in
                let s' =
                  if (not sparse) && n land 127 = 127 then flatten_mem size s' else s'
                in
                go (n + 1) s' w'
            | _ -> (s, w)
          in
          let init =
            {
              regs = (fun _ -> Z0);
              mem =
                (fun x ->
                  if Int64.unsigned_compare (int64_of_z x) mem_size < 0 then Z0
                  else failwith "read outside memory");
              pc = Z0;
              fuel = z_of_int64 fuel;
              stat = Running;
            }
          in
          let s, w = go 0 init Z0 in
          let st, halt = status_line s.stat in
          let hash = ref (if sparse then 0L else 0xcbf29ce484222325L) in
          for j = 0 to size - 1 do
            let b = int64_of_z (s.mem (z_of_int j)) in
            hash := Int64.mul (Int64.logxor !hash b) 1099511628211L
          done;
          Printf.printf "%d %Lu %Lu %Lu %Lu" st halt (int64_of_z s.pc)
            (int64_of_z s.fuel) (int64_of_z w);
          for r = 0 to 15 do
            Printf.printf " %Lu" (int64_of_z (s.regs (z_of_int r)))
          done;
          Printf.printf " %Lu\n" !hash)
    done
  with End_of_file -> ()
