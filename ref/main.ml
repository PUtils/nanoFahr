(* Runs the specification itself on test vectors, printing the same line as
   tests/harness.h. Reads: mem_size fuel granted_mask hexcode. *)

open Nanofahr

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

(* The same test host as tests/harness.h. The world is an integer. *)
let test_host cap a0 a1 world =
  let w = int64_of_z world in
  let open Int64 in
  let ret =
    add (add (add (int64_of_z a0) (mul 3L (int64_of_z a1))) w) (int64_of_z cap)
  in
  (z_of_int64 ret, z_of_int64 (add w 1L))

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

let () =
  try
    while true do
      let line = input_line stdin in
      Scanf.sscanf line "%Lu %Lu %Lu %s" (fun mem_size fuel mask hex ->
          let code = parse_hex hex in
          let size = Int64.to_int mem_size in
          let prog =
            {
              code_byte =
                (fun i -> byte_table.(Char.code (Bytes.get code (int_of_z i))));
              code_len = z_of_int (Bytes.length code / 8);
              mem_size = z_of_int64 mem_size;
              granted =
                (fun c ->
                  let k = int64_of_z c in
                  Int64.unsigned_compare k 64L < 0
                  && Int64.logand (Int64.shift_right_logical mask (Int64.to_int k)) 1L = 1L);
            }
          in
          let rec go n s w =
            match s.stat with
            | Running ->
                let s', w' = step test_host prog s w in
                let s' = flatten_regs s' in
                let s' = if n land 127 = 127 then flatten_mem size s' else s' in
                go (n + 1) s' w'
            | _ -> (s, w)
          in
          let init =
            {
              regs = (fun _ -> Z0);
              mem = (fun x -> if int_of_z x < size then Z0 else failwith "read outside memory");
              pc = Z0;
              fuel = z_of_int64 fuel;
              stat = Running;
            }
          in
          let s, w = go 0 init Z0 in
          let st, halt = status_line s.stat in
          let hash = ref 0xcbf29ce484222325L in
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
