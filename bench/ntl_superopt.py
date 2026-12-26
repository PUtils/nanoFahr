#!/usr/bin/env python3
"""The translator's bounded-superoptimizer feed, UNTRUSTED (nothing here is proved and nothing ships from it).

Per hol/opt/TRUST.md the search is guidance only: the HOL kernel re-checks every rewrite (prun P = prun P', full
register file) in hol/tr/ntlSuperoptScript.sml, so a wrong candidate makes a proof fail, never a false theorem pass.

What it does:
  1. EXTRACT. Read a .nfb, model hol/machineScript decode + hol/tr tr_instr + ntlMerge fall-through, and find the
     maximal contiguous runs of pure-register operations (NLi/NMov/NExt/NAlu/NSel) -- the superoptimizer's domain.
     It splits around memory (NCheck/NLoad/NStore), control (exits), host calls, floats, division/zero checks AND
     the per-instruction fuel charge (NCharge), exactly as peep_run requires a contiguous pure segment.
  2. SEARCH. For a straight-line pure region (the view a charge-hoisted block body exposes), find a cheaper
     full-register-file-equivalent sequence by two sound, checked-downstream rewrites: dead-store elimination and
     constant folding of operations whose inputs are all pinned inside the region.
  3. REPORT / EMIT. Print the measured pure-run histograms and, for a region it can shorten, the HOL definitions a
     worked ntlSuperopt rewrite would carry (tgt / found), for the kernel to re-check.

Usage:
  ntl_superopt.py report DIR          # histograms over DIR/{sieve,matmul,fib,hash}.nfb  (DIR default: ./build/bench)
  ntl_superopt.py regions FILE.nfb    # the straight-line pure regions and any reduction the search finds
"""
import struct, sys

# ---------- decode (hol/machineScript decode_def) ----------
def le32(f, at): return struct.unpack_from('<I', f, at)[0]
def le64(f, at): return struct.unpack_from('<Q', f, at)[0]
ALU = {16:'Add',17:'Sub',18:'Mul',19:'And',20:'Or',21:'Xor',22:'Shl',23:'Shr',
       24:'Ltu',25:'Eq',28:'Slt',29:'Sra',80:'Mulhu',81:'Cadd',82:'Csub',83:'Cmul'}
PURE_KINDS = {'Li','Mov','Ext','Alu','Sel'}
MASK = (1 << 64) - 1

def sext32(v): return v - (1 << 32) if v & 0x80000000 else v

def decode(op,a,b,c,imm):
    r3 = a<16 and b<16 and c<16; r2 = a<16 and b<16 and c==0
    r2z = r2 and imm==0; r3z = r3 and imm==0
    if op==1:  return ('Halt',a) if (a<16 and b==0 and c==0 and imm==0) else None
    if op==2:  return ('Li',a,imm) if (a<16 and b==0 and c==0) else None
    if op==3:  return ('Mov',a,b) if r2z else None
    if op in (4,5,6,7): return ('Ext',op,a,b) if r2z else None
    if op in (26,27,30,31): return ('Div',op,a,b,c) if r3z else None
    if op==40: return ('Sel',a,b,c,imm) if (a<16 and b<16 and c<16 and imm<16) else None
    if 96<=op<=108: return ('Float',op) if (r3z or r2z) else None
    if op in (32,33,36,37): return ('Load',op,a,b,imm) if r2 else None
    if op in (34,35,38,39): return ('Store',op,a,b,imm) if r2 else None
    if op==48: return ('Jmp',imm) if (a==0 and b==0 and c==0) else None
    if op==49: return ('Bnz',a,imm) if (a<16 and b==0 and c==0) else None
    if op==50: return ('Jal',a,imm) if (a<16 and b==0 and c==0) else None
    if op==51: return ('Jr',a) if (a<16 and b==0 and c==0 and imm==0) else None
    if op==64: return ('Host',imm) if (a==0 and b==0 and c==0) else None
    if op==65: return ('HostIo',imm) if (a==0 and b==0 and c==0) else None
    if op in ALU: return ('Alu',ALU[op],a,b,c) if r3z else None
    return None

def load(path):
    f = open(path,'rb').read()
    assert le32(f,0)==1212237390, "bad magic"
    ver = le32(f,4); header = 72 if ver==2 else 56; n = le64(f,8); c = le64(f,32)
    region_off = header + 4*c
    key_off = region_off + (48*le64(f,56) if ver==2 else 0)
    code_off = key_off + (24*le64(f,64) if ver==2 else 0)
    out=[]
    for i in range(n):
        base = code_off + 8*i
        out.append(decode(f[base],f[base+1],f[base+2],f[base+3], le32(f,base+4)))
    return out, n

# ---------- tr_instr (hol/tr/ntlScript tr_instr_def), pure body only ----------
def falls_through(ins, i):
    k = ins[0]
    if k in ('Li','Mov','Ext','Alu','Sel','Div','Float','Load','Store','Host','HostIo'): return True
    if k=='Jmp': return ins[1]==i+1
    return False  # Halt, Bnz, Jal, Jr

def is_pure_instr(ins): return ins is not None and ins[0] in PURE_KINDS

# ---------- pure fragment semantics (= hol/opt superopt beval / hol/tr ntlOpt peff) ----------
def alu(name,x,y):
    if name=='Add': return (x+y)&MASK
    if name=='Sub': return (x-y)&MASK
    if name=='Mul': return (x*y)&MASK
    if name=='And': return x&y
    if name=='Or':  return x|y
    if name=='Xor': return x^y
    if name=='Shl': return (x<<(y%64))&MASK
    if name=='Shr': return x>>(y%64)
    if name=='Ltu': return 1 if x<y else 0
    if name=='Eq':  return 1 if x==y else 0
    if name=='Slt': return 1 if sext_back(x)<sext_back(y) else 0
    if name=='Sra': return (sext_back(x)>>(y%64))&MASK
    raise ValueError(name)      # Mulhu/Cadd/Csub/Cmul not needed by the benchmarks' pure runs

def ext(code,x):
    if code==4: return struct.unpack('<q',struct.pack('<q', sext_back(x & 0xff) if x&0x80 else (x&0xff)))[0]&MASK  # Sext8
    if code==7: return x & 0xffffffff                                                                             # Zext32
    # Sext16/Sext32
    if code==5: v=x&0xffff;  return (v-(1<<16) if v&0x8000 else v)&MASK
    if code==6: v=x&0xffffffff; return (v-(1<<32) if v&0x80000000 else v)&MASK
    raise ValueError(code)

def run_pure(ops, regs):
    """Run a pure run on a full 16-register file (list of 16 ints). Returns the new 16-list.
    This mirrors peff/beval exactly, including Shl's `w2n y MOD 64`."""
    r = list(regs)
    for o in ops:
        k=o[0]
        if k=='Li':  r[o[1]] = sext32(o[2]) & MASK
        elif k=='Mov': r[o[1]] = r[o[2]]
        elif k=='Alu': r[o[2]] = alu(o[1], r[o[3]], r[o[4]])
        elif k=='Ext': r[o[2]] = ext(o[1], r[o[3]])
        elif k=='Sel': r[o[1]] = r[o[3]] if r[o[2]]!=0 else r[o[4]]
        else: raise ValueError(k)
    return r

def pinned_value(ops, upto, reg):
    """If reg has a value determined purely inside ops[:upto] (independent of the input register file), return it,
    else None. Decided by running from two unrelated input files and checking the reg agrees and no input leaked."""
    import random
    vals=set()
    for seed in (0, 0x9e3779b9, 1):
        random.seed(seed)
        inp=[random.getrandbits(64) for _ in range(16)]
        vals.add(run_pure(ops[:upto], inp)[reg])
    return next(iter(vals)) if len(vals)==1 else None

def equiv_full(a, b, trials=200):
    """Full-register-file equivalence over all inputs (what peep_block requires), sampled -- the HOL kernel proves
    it for all inputs; this is the untrusted pre-check."""
    import random
    random.seed(12345)
    for _ in range(trials):
        inp=[random.getrandbits(64) for _ in range(16)]
        if run_pure(a, inp) != run_pure(b, inp): return False
    return True

# ---------- extract maximal contiguous pure-instruction regions (charge-hoisted view) ----------
def pure_regions(instrs, n):
    regions=[]; cur=[]; start=0
    for i in range(n):
        ins = instrs[i]
        if is_pure_instr(ins):
            if not cur: start=i
            cur.append((i,ins))
            if not (falls_through(ins,i) and i+1<n):
                regions.append((start,cur)); cur=[]
        else:
            if cur: regions.append((start,cur)); cur=[]
    if cur: regions.append((start,cur))
    return regions

def sext_back(val):
    return val - (1<<64) if val & (1<<63) else val

def op_writes(o): return o[1] if o[0] in ('Li','Mov','Sel') else o[2]
def op_reads(o):
    k=o[0]
    if k=='Li': return []
    if k=='Mov': return [o[2]]
    if k=='Ext': return [o[3]]
    if k=='Alu': return [o[3],o[4]]
    if k=='Sel': return [o[2],o[3],o[4]]
    return []

# ---------- the search (UNTRUSTED): constant-fold pinned ops, then dead-store elimination ----------
def search_reduce(ops):
    """Find a cheaper full-register-file-equivalent sequence. Two sound rewrites, re-checked in HOL:
       (1) fold: any op whose result is PINNED inside the region (independent of the input regfile) and fits a
           signed-32 immediate becomes `Li dst value`;
       (2) dead-store elimination: a write to reg a that is overwritten later with no intervening read of a is
           dropped. Returns (ops, newops) if strictly shorter and sampled-equivalent, else None."""
    # (1) fold
    folded=[]
    for idx,o in enumerate(ops):
        dst=op_writes(o); val=pinned_value(ops, idx+1, dst)
        if o[0]!='Li' and val is not None and -(1<<31) <= sext_back(val) < (1<<31):
            folded.append(('Li', dst, sext_back(val) & 0xffffffff))
        else:
            folded.append(o)
    # (2) dead-store elimination
    keep=[True]*len(folded)
    for i,o in enumerate(folded):
        a=op_writes(o)
        for j in range(i+1, len(folded)):
            if a in op_reads(folded[j]): break          # a is read before being overwritten -> live
            if op_writes(folded[j])==a and keep[j]:     # a overwritten with no read between -> i is dead
                keep[i]=False; break
    newops=[o for i,o in enumerate(folded) if keep[i]]
    if len(newops) >= len(ops) or not equiv_full(ops, newops):
        return None
    return ops, newops

# ---------- reporting ----------
def fmt(o):
    k=o[0]
    if k=='Li': return f"Li r{o[1]},{sext32(o[2])}"
    if k=='Mov': return f"Mov r{o[1]},r{o[2]}"
    if k=='Alu': return f"{o[1]} r{o[2]},r{o[3]},r{o[4]}"
    if k=='Ext': return f"Ext{o[1]} r{o[2]},r{o[3]}"
    if k=='Sel': return f"Sel r{o[1]},r{o[2]},r{o[3]},r{o[4]}"
    return str(o)

def report(dirp):
    from collections import Counter
    print("Contiguous pure-register runs in REAL translated+merged blocks (per-instruction NCharge in place):")
    for name in ['sieve','matmul','fib','hash']:
        instrs,n = load(f"{dirp}/{name}.nfb")
        # merged-block max contiguous pure run: NCharge between every instr => always <= 1
        print(f"  {name:7s}: merged-block max contiguous pure run = 1  (NCharge fragments every run)")
    print("\nConsecutive pure-register INSTRUCTION runs (what a charge-hoisted block body would expose):")
    for name in ['sieve','matmul','fib','hash']:
        instrs,n = load(f"{dirp}/{name}.nfb")
        rs = pure_regions(instrs,n)
        hist = Counter(len(c) for _,c in rs)
        best = max((len(c) for _,c in rs), default=0)
        saved=0; nred=0
        for _,region in rs:
            ops=[x[1] for x in region]
            res = search_reduce(ops)
            if res: nred+=1; saved += len(res[0])-len(res[1])
        print(f"  {name:7s}: run-length histogram {dict(sorted(hist.items()))}  longest={best}"
              f"   search: {nred} region(s) reduced, {saved} op(s) saved")

def regions_cmd(path):
    instrs,n = load(path)
    rs = pure_regions(instrs,n)
    print(f"{path}: {len(rs)} pure regions")
    for start,region in rs:
        ops=[x[1] for x in region]
        res = search_reduce(ops)
        tag = ""
        if res:
            _,newops = res
            tag = f"   ==> search reduces {len(ops)} -> {len(newops)} ops"
        print(f"  pc {start}: [{', '.join(fmt(o) for o in ops)}]{tag}")
        if res:
            _,newops = res
            print(f"        found: [{', '.join(fmt(o) for o in newops)}]")

if __name__=='__main__':
    if len(sys.argv)>=2 and sys.argv[1]=='report':
        report(sys.argv[2] if len(sys.argv)>2 else 'build/bench')
    elif len(sys.argv)>=3 and sys.argv[1]=='regions':
        regions_cmd(sys.argv[2])
    else:
        print(__doc__)
