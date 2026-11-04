(* Reads op x y want, in hex, and checks the extracted specification against the hardware. *)
let rec pos_of_int64 (v : int64) : X.positive =
  if v = 1L then X.XH
  else if Int64.logand v 1L = 1L then X.XI (pos_of_int64 (Int64.shift_right_logical v 1))
  else X.XO (pos_of_int64 (Int64.shift_right_logical v 1))
let z_of_u64 (v : int64) : X.z =
  if v = 0L then X.Z0
  else if Int64.compare v 0L > 0 then X.Zpos (pos_of_int64 v)
  else (* top bit set: build it as two parts through positive doubling *)
    let rec app (p : int64) n acc = if n = 0 then acc else
      let bit = Int64.logand (Int64.shift_right_logical p (n-1)) 1L = 1L in
      app p (n-1) (if bit then X.XI acc else X.XO acc) in
    X.Zpos (app v 63 X.XH)
let rec int64_of_pos = function
  | X.XH -> 1L
  | X.XO p -> Int64.shift_left (int64_of_pos p) 1
  | X.XI p -> Int64.logor (Int64.shift_left (int64_of_pos p) 1) 1L
let u64_of_z = function X.Z0 -> 0L | X.Zpos p -> int64_of_pos p | X.Zneg _ -> failwith "negative"
let () =
  let n = ref 0 and bad = ref 0 in
  (try while true do
    Scanf.scanf " %d %Lx %Lx %Lx" (fun op x y want ->
      let zx = z_of_u64 x and zy = z_of_u64 y in
      let r = match op with
        | 0 -> X.fadd zx zy | 1 -> X.fsub zx zy | 2 -> X.fmul zx zy | 3 -> X.fdiv zx zy
        | _ -> X.fsqrt zx in
      incr n;
      if u64_of_z r <> want then begin
        incr bad;
        if !bad < 5 then Printf.printf "op %d %Lx %Lx: spec %Lx hardware %Lx\n" op x y (u64_of_z r) want
      end)
  done with End_of_file | Scanf.Scan_failure _ -> ());
  Printf.printf "%d cases, %d differ\n" !n !bad
