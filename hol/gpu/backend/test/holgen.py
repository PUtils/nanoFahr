"""Kernels as a HOL script that runs the proved lowering and a backend's printer or encoder on each and writes its code to a file.
Run it with hol in hol/gpu/backend, after the theories are built: hol < FILE. Test code only."""
import json
import os

UN = ['INeg', 'INot', 'FNeg', 'FAbs', 'FSqrt', 'FToI', 'FToU', 'IToF', 'UToF']
BIN = ['IAdd', 'ISub', 'IMul', 'UDiv', 'SDiv', 'URem', 'SRem', 'IAnd', 'IOr', 'IXor', 'IShl', 'UShr', 'SShr',
       'IEq', 'INe', 'ULt', 'SLt', 'ULe', 'SLe', 'FAdd', 'FSub', 'FMul', 'FDiv', 'FEq', 'FLt', 'FLe']
AOP = ['AAdd', 'AUMin', 'AUMax', 'ASMin', 'ASMax', 'AAnd', 'AOr', 'AXor']


def space(p): return 'Shared' if p[0] == 'Shared' else '(Buf %d)' % p[1]


def exp(e):
    t = e[0]
    if t == 'Const': return '(Const %dw)' % e[1]
    if t == 'Reg': return '(Reg %d)' % e[1]
    if t == 'Un': return '(Un %s %s)' % (UN[e[1]], exp(e[2]))
    if t == 'Bin': return '(Bin %s %s %s)' % (BIN[e[1]], exp(e[2]), exp(e[3]))
    return t


def stmt(s):
    k = s[0]
    if k in ('Skip', 'Barrier'): return k
    if k == 'Set': return '(Set %d %s)' % (s[1], exp(s[2]))
    if k == 'Load': return '(Load %d %s %s)' % (s[1], space(s[2]), exp(s[3]))
    if k == 'Store': return '(Store %s %s %s)' % (space(s[1]), exp(s[2]), exp(s[3]))
    if k == 'Atomic': return '(Atomic %s %s %s %s)' % (AOP[s[1]], space(s[2]), exp(s[3]), exp(s[4]))
    if k == 'Seq': return '(Seq %s %s)' % (stmt(s[1]), stmt(s[2]))
    if k == 'If': return '(If %s %s %s)' % (exp(s[1]), stmt(s[2]), stmt(s[3]))
    if k == 'Loop': return '(Loop %d %d %s)' % (s[1], s[2], stmt(s[3]))
    raise ValueError(k)


CODE = {'metal': lambda nh, gs: 'SOME (pkernel (msl_k lk %d))' % nh,
        'wgsl': lambda nh, gs: 'wkernel (tree_k lk %d)' % nh,
        'hlsl': lambda nh, gs: 'hkernel (tree_k lk %d) %d' % (nh, gs),
        'spirv': lambda nh, gs: 'case spv_k lk %d of NONE => NONE | SOME sm => spv_enc sm' % nh}

HEAD = '''
val _ = app load ["wordsLib", "stringLib", "gpuLowerTheory", "gpuMslProofTheory", "gpuSpirvBinTheory", "gpuWgslTheory", "gpuHlslTheory"];
open HolKernel boolLib bossLib;
fun write path f = let val s = BinIO.openOut path in (f s; BinIO.closeOut s) end;
fun text path tm = write path (fn s => BinIO.output (s, Byte.stringToBytes (stringSyntax.fromHOLstring tm)));
fun word s w =
  let val n = Arbnum.toInt (wordsSyntax.dest_word_literal w)
  in app (fn k => BinIO.output1 (s, Word8.fromInt ((n div k) mod 256))) [1, 256, 65536, 16777216] end;
fun words path tm = write path (fn s => app (word s) (fst (listSyntax.dest_list tm)));
fun go out path q =
  let val tm = rhs (concl (EVAL (Term q))) in
    if optionSyntax.is_some tm then (out path (optionSyntax.dest_some tm); print ("WROTE " ^ path ^ "\\n"))
    else print ("REFUSED " ^ path ^ ": " ^ String.substring (term_to_string tm ^ String.implode (List.tabulate (300, fn _ => #" ")), 0, 300) ^ "\\n")
  end handle e => print ("FAILED " ^ path ^ "\\n");
'''


# The targets that get the GPU's own float add, sub and mul where exact (lower_kh T); FAHRGPU_INT=1 gives every target the integer
# code, to compare.
HW = () if os.environ.get('FAHRGPU_INT') else ('spirv', 'hlsl', 'metal')


def script(target, tests):
    out = [HEAD]
    for path, t in tests:
        nh = len(t['handles'])
        out.append('val _ = go %s %s `case lower_kh %s <| body := %s ; shared := %d |> %d of NONE => NONE | SOME lk => %s`;\n' % (
            'words' if target == 'spirv' else 'text', json.dumps(path), 'T' if target in HW else 'F', stmt(t['body']), t['wsize'], nh,
            CODE[target](nh, t['gs'])))
    return ''.join(out)
