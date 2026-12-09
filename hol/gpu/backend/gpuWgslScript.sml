(* The structured shader as WGSL (docs/design/graphics.md, "Backends").

   Every value is a u32; a signed operation reads it with bitcast<i32>. Buffer b is `b<b>` at @group(0) @binding(b), `info` the
   read-only one after them. The workgroup size is the override constant `wgs`, so one module serves every shape; the kernel reads it
   from info. The entry point sets every `var` to 0. `{ ... }` is a compound statement, `let` a value fixed at its declaration.

   Read from the WGSL specification: u32 arithmetic wraps modulo 2^32; `>>` on i32 is arithmetic; `/` and `%` on i32 truncate toward 0;
   u32(bool) is 1 or 0; workgroupBarrier orders the workgroup's memory among its invocations and must be reached uniformly. An atomic
   needs an atomic type, so a buffer any atomic touches is array<atomic<...>>, and every access to it is an atomic one, which reads and
   writes the same word. WGSL rounds a float operation up or down and may fuse it with another, so a kernel with one of gpuTree's float
   operations is refused. *)
Theory gpuWgsl
Ancestors
  gpuMachine gpuMsl gpuTree words string
Libs
  wordsLib

Definition wbits_def:
  wbits e = "bitcast<i32>(" ++ e ++ ")"
End

Definition wtop_def:
  wtop TPlus = " + " /\ wtop TMinus = " - " /\ wtop TTimes = " * " /\ wtop TAnd = " & " /\ wtop TOr = " | " /\ wtop TXor = " ^ " /\
  wtop TShl = " << " /\ wtop TShr = " >> " /\ wtop TDiv = " / " /\ wtop TMod = " % "
End

Definition wtcmp_def:
  wtcmp TEq = " == " /\ wtcmp TNe = " != " /\ wtcmp TLt = " < " /\ wtcmp TLe = " <= "
End

Definition wexp_def:
  wexp (TLit w) = lit w /\
  wexp (TVar v) = "v" ++ num_str v /\
  wexp TLid = "lid.x" /\
  wexp TGid = "gid.x" /\
  wexp (TInfo i) = "info[" ++ num_str i ++ "]" /\
  wexp (TNot e) = "(~" ++ wexp e ++ ")" /\
  wexp (TBin op a b) = "(" ++ wexp a ++ wtop op ++ wexp b ++ ")" /\
  wexp (TSBin op a b) =
    "bitcast<u32>(" ++ wbits (wexp a) ++
    (case op of TSShr => " >> " ++ wexp b | TSDiv => " / " ++ wbits (wexp b) | TSMod => " % " ++ wbits (wexp b)) ++ ")" /\
  wexp (TCmp op a b) = "u32(" ++ wexp a ++ wtcmp op ++ wexp b ++ ")" /\
  wexp (TSCmp op a b) = "u32(" ++ wbits (wexp a) ++ wtcmp op ++ wbits (wexp b) ++ ")" /\
  wexp (TFBin op a b) = "0u"                     (* never: wkernel refuses it *)
End

Definition wref_def:
  wref p e = (case p of TBuf b => "b" ++ num_str b | TSh => "sh") ++ "[" ++ wexp e ++ "]"
End

Definition waname_def:
  waname AAdd = "atomicAdd" /\ waname AUMin = "atomicMin" /\ waname AUMax = "atomicMax" /\ waname ASMin = "atomicMin" /\
  waname ASMax = "atomicMax" /\ waname AAnd = "atomicAnd" /\ waname AOr = "atomicOr" /\ waname AXor = "atomicXor"
End

(* b is the whole body: a buffer is atomic, or of i32, by what is anywhere in it. *)
Definition wstmt_def:
  wstmt b TNop = "" /\
  wstmt b (TSet v e) = "v" ++ num_str v ++ " = " ++ wexp e ++ ";\n" /\
  wstmt b (TRead v p e) =
    "v" ++ num_str v ++ " = " ++
    (if tint b p then "bitcast<u32>(atomicLoad(&" ++ wref p e ++ "))"
     else if tatoms p b <> [] then "atomicLoad(&" ++ wref p e ++ ")" else wref p e) ++ ";\n" /\
  wstmt b (TWrite p e1 e2) =
    (if tint b p then "atomicStore(&" ++ wref p e1 ++ ", " ++ wbits (wexp e2) ++ ")"
     else if tatoms p b <> [] then "atomicStore(&" ++ wref p e1 ++ ", " ++ wexp e2 ++ ")"
     else wref p e1 ++ " = " ++ wexp e2) ++ ";\n" /\
  wstmt b (TAtomic op p e1 e2) =
    waname op ++ "(&" ++ wref p e1 ++ ", " ++ (if tint b p then wbits (wexp e2) else wexp e2) ++ ");\n" /\
  wstmt b TBarrier = "workgroupBarrier();\n" /\
  wstmt b (TSeq s1 s2) = wstmt b s1 ++ wstmt b s2 /\
  wstmt b (TJust s) = "{\n" ++ wstmt b s ++ "}\n" /\
  wstmt b (TIf e s1 s2) = "if (" ++ wexp e ++ " != 0u) {\n" ++ wstmt b s1 ++ "} else {\n" ++ wstmt b s2 ++ "}\n" /\
  wstmt b (TFor v e s) =
    "{\nlet n" ++ num_str v ++ " = " ++ wexp e ++ ";\nfor (v" ++ num_str v ++ " = 0u; v" ++ num_str v ++ " < n" ++
    num_str v ++ "; v" ++ num_str v ++ " = v" ++ num_str v ++ " + 1u) {\n" ++ wstmt b s ++ "}\n}\n"
End

Definition wty_def:
  wty b p = if tint b p then "atomic<i32>" else if tatoms p b <> [] then "atomic<u32>" else "u32"
End

Definition wkernel_def:
  wkernel tk =
    if ~ttyped tk \/ tsfl tk.tbody then NONE else SOME
     (CONCAT (GENLIST (\i. "@group(0) @binding(" ++ num_str i ++ ") var<storage, read_write> b" ++ num_str i ++ ": array<" ++
                           wty tk.tbody (TBuf i) ++ ">;\n") tk.tbufs) ++
      "@group(0) @binding(" ++ num_str tk.tbufs ++ ") var<storage, read> info: array<u32>;\n" ++
      "var<workgroup> sh: array<" ++ wty tk.tbody TSh ++ ", " ++ num_str (MAX tk.tsh 1) ++ ">;\n" ++
      "override wgs: u32 = 64u;\n\n@compute @workgroup_size(wgs)\n" ++
      "fn main(@builtin(local_invocation_id) lid: vec3<u32>, @builtin(workgroup_id) gid: vec3<u32>) {\n" ++
      CONCAT (MAP (\v. "var v" ++ num_str v ++ ": u32 = 0u;\n") (nub (tsvars tk.tbody))) ++
      "for (var z = lid.x; z < " ++ num_str tk.tsh ++ "u; z = z + info[0]) { " ++
      (if tint tk.tbody TSh then "atomicStore(&sh[z], 0i)" else if tatoms TSh tk.tbody <> [] then "atomicStore(&sh[z], 0u)"
       else "sh[z] = 0u") ++ "; }\nworkgroupBarrier();\n" ++
      wstmt tk.tbody tk.tbody ++ "}\n")
End
