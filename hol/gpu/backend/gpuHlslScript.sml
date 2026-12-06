(* The structured shader as HLSL, for D3D12 and shader model 6 (docs/design/graphics.md, "Backends").

   Every value is a uint; a signed operation reads it with si, which is asint. It is a function of the shader's own because glslang 16
   folds asint of a literal to a wrong constant. srem is the remainder as a - (a / b) * b, because HLSL defines % only for operands of
   the same sign. Buffer b is `b<b>`, an RWStructuredBuffer at u<b>; `info` is the
   StructuredBuffer at t0. HLSL fixes a group's size when it is compiled, so the printer takes it, and a kernel is compiled once for
   each size it is dispatched with.

   Read from the HLSL and Direct3D 12 documentation: uint arithmetic wraps modulo 2^32; `>>` on int is arithmetic; `/` on int
   truncates toward 0; uint(bool) is 1 or 0; GroupMemoryBarrierWithGroupSync orders groupshared memory among the group's threads and must
   be reached uniformly. InterlockedMin and InterlockedMax are signed or unsigned by the type of the word, so a buffer a signed one
   applies to is of int. A float operation is fadd, fsub or fmul, each of which computes into a `precise` float, which the compiler may
   not fuse with another operation, from the operands' bits by asfloat, and gives the result's bits by asuint. Interlocked operations and plain accesses may be on the same buffer; FahrGPU's rules keep them apart in time. *)
Theory gpuHlsl
Ancestors
  gpuMachine gpuMsl gpuTree gpuWgsl words string
Libs
  wordsLib

Definition hexp_def:
  hexp (TLit w) = lit w /\
  hexp (TVar v) = "v" ++ num_str v /\
  hexp TLid = "lid.x" /\
  hexp TGid = "gid.x" /\
  hexp (TInfo i) = "info[" ++ num_str i ++ "]" /\
  hexp (TNot e) = "(~" ++ hexp e ++ ")" /\
  hexp (TBin op a b) = "(" ++ hexp a ++ wtop op ++ hexp b ++ ")" /\
  hexp (TSBin op a b) =
    (case op of TSShr => "asuint(si(" ++ hexp a ++ ") >> " ++ hexp b ++ ")"
              | TSDiv => "asuint(si(" ++ hexp a ++ ") / si(" ++ hexp b ++ "))"
              | TSMod => "srem(" ++ hexp a ++ ", " ++ hexp b ++ ")") /\
  hexp (TCmp op a b) = "uint(" ++ hexp a ++ wtcmp op ++ hexp b ++ ")" /\
  hexp (TSCmp op a b) = "uint(si(" ++ hexp a ++ ")" ++ wtcmp op ++ "si(" ++ hexp b ++ "))" /\
  hexp (TFBin op a b) = (case op of TFAdd => "fadd(" | TFSub => "fsub(" | TFMul => "fmul(") ++ hexp a ++ ", " ++ hexp b ++ ")"
End

Definition href_def:
  href p e = (case p of TBuf b => "b" ++ num_str b | TSh => "sh") ++ "[" ++ hexp e ++ "]"
End

Definition haname_def:
  haname AAdd = "InterlockedAdd" /\ haname AUMin = "InterlockedMin" /\ haname AUMax = "InterlockedMax" /\
  haname ASMin = "InterlockedMin" /\ haname ASMax = "InterlockedMax" /\ haname AAnd = "InterlockedAnd" /\
  haname AOr = "InterlockedOr" /\ haname AXor = "InterlockedXor"
End

Definition hval_def:
  hval b p e = if tint b p then "si(" ++ hexp e ++ ")" else hexp e
End

Definition hstmt_def:
  hstmt b TNop = "" /\
  hstmt b (TSet v e) = "v" ++ num_str v ++ " = " ++ hexp e ++ ";\n" /\
  hstmt b (TRead v p e) =
    "v" ++ num_str v ++ " = " ++ (if tint b p then "asuint(" ++ href p e ++ ")" else href p e) ++ ";\n" /\
  hstmt b (TWrite p e1 e2) = href p e1 ++ " = " ++ hval b p e2 ++ ";\n" /\
  hstmt b (TAtomic op p e1 e2) = haname op ++ "(" ++ href p e1 ++ ", " ++ hval b p e2 ++ ");\n" /\
  hstmt b TBarrier = "GroupMemoryBarrierWithGroupSync();\n" /\
  hstmt b (TSeq s1 s2) = hstmt b s1 ++ hstmt b s2 /\
  hstmt b (TJust s) = "{\n" ++ hstmt b s ++ "}\n" /\
  hstmt b (TIf e s1 s2) = "if (" ++ hexp e ++ " != 0u) {\n" ++ hstmt b s1 ++ "} else {\n" ++ hstmt b s2 ++ "}\n" /\
  hstmt b (TFor v e s) =
    "{\nconst uint n" ++ num_str v ++ " = " ++ hexp e ++ ";\n[loop] for (v" ++ num_str v ++ " = 0u; v" ++ num_str v ++ " < n" ++
    num_str v ++ "; v" ++ num_str v ++ " = v" ++ num_str v ++ " + 1u) {\n" ++ hstmt b s ++ "}\n}\n"
End

Definition hty_def:
  hty b p = if tint b p then "int" else "uint"
End

Definition hkernel_def:
  hkernel tk gs =
    if ~ttyped tk then NONE else SOME
     (CONCAT (GENLIST (\i. "RWStructuredBuffer<" ++ hty tk.tbody (TBuf i) ++ "> b" ++ num_str i ++ " : register(u" ++ num_str i ++
                           ");\n") tk.tbufs) ++
      "StructuredBuffer<uint> info : register(t0);\n" ++
      "int si(uint x) { return asint(x); }\n" ++
      "uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }\n" ++
      "uint fadd(uint a, uint b) { precise float r = asfloat(a) + asfloat(b); return asuint(r); }\n" ++
      "uint fsub(uint a, uint b) { precise float r = asfloat(a) - asfloat(b); return asuint(r); }\n" ++
      "uint fmul(uint a, uint b) { precise float r = asfloat(a) * asfloat(b); return asuint(r); }\n" ++
      "groupshared " ++ hty tk.tbody TSh ++ " sh[" ++ num_str (MAX tk.tsh 1) ++ "];\n\n" ++
      "[numthreads(" ++ num_str gs ++ ", 1, 1)]\n" ++
      "void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)\n{\n" ++
      CONCAT (MAP (\v. "uint v" ++ num_str v ++ " = 0u;\n") (nub (tsvars tk.tbody))) ++
      "[loop] for (uint z = lid.x; z < " ++ num_str tk.tsh ++ "u; z = z + info[0]) { sh[z] = 0; }\n" ++
      "GroupMemoryBarrierWithGroupSync();\n" ++
      hstmt tk.tbody tk.tbody ++ "}\n")
End
