// The conformance vectors of tests/conformance.py on the VM of NfVm.HC: web/test/harness.h and vectors.c, by hand, in HolyC.
// Reads one vector a line, "mem_size fuel granted_mask modules hexcode" ("-" for no code), runs it to the end with the test
// hosts, and prints its final state as the HOL4 reference does, "status halt pc fuel world r0 .. r15 hash", to the serial
// port. Test code only. Needs NfFloat, NfVm and NfRun included first.

#define NF_TEST_IO_CAP		32
#define NF_TEST_LYING_CAP	7

U8 nf_test_io_buf[NF_TEST_IO_CAP];

// The test hosts of hol/vm/test/harness_ffi.c and hol/ref: the answer depends on everything they were given and on how many
// calls came before.
U64 NfTestHost(U8 *ctx,U32 cap,U64 a0,U64 a1)
{
  U64 *world=ctx,ret;
  ret=a0+3*a1+*world+cap;
  *world=*world+1;
  return ret;
}

U64 NfTestHostIo(U8 *ctx,U32 cap,U64 arg,U8 *buf,U64 in_len,U64 out_limit,U64 *out_len)
{
  U64 *world=ctx,ret,n=in_len,i;
  ret=arg+3*in_len+*world+cap;
  *world=*world+1;
  if (cap==NF_TEST_LYING_CAP) {
    *out_len=out_limit+1;
    return ret;
  }
  if (n>out_limit)
    n=out_limit;
  for (i=0;i<n;i++)
    buf[i]=buf[i]+1;
  *out_len=n;
  return ret;
}

// The next decimal number at *_p, as a U64, wrapping as the C's %llu does not need to.
U64 NfNum(U8 **_p)
{
  U8 *p=*_p;
  U64 v=0;
  while (*p==' ')
    p++;
  while ('0'<=*p<='9') {
    v=v*10+(*p-'0');
    p++;
  }
  *_p=p;
  return v;
}

I64 NfHexVal(U8 c)
{
  if ('0'<=c<='9')
    return c-'0';
  if ('a'<=c<='f')
    return c-'a'+10;
  return -1;
}

// Runs every vector in the file at path. Returns how many.
I64 NfVectors(U8 *path)
{
  I64 size=0,count=0,n,k,r;
  U8 *text,*p,*q,*code,*mem,granted[64],out[1024];
  U64 mem_size,fuel,mask,modules,world,hash,j;
  nf_prog prog;
  nf_state st;

  text=FileRead(path,&size);
  if (!text) {
    NfSay("NfVectors: cannot read the vectors");
    return 0;
  }
  code=MAlloc(size/2+8);
  p=text;
  while (p<text+size && *p) {
    mem_size=NfNum(&p);
    fuel=NfNum(&p);
    mask=NfNum(&p);
    modules=NfNum(&p);
    while (*p==' ')
      p++;
    n=0;
    if (*p=='-')
      p++;
    else
      while (NfHexVal(p[0])>=0 && NfHexVal(p[1])>=0) {
	code[n++]=NfHexVal(p[0])<<4|NfHexVal(p[1]);
	p+=2;
      }
    while (*p && *p!='\n')
      p++;
    if (*p=='\n')
      p++;

    for (k=0;k<64;k++)
      granted[k]=mask>>k&1;
    mem=MAlloc(mem_size+8);
    MemSet(mem,0,mem_size);
    world=0;
    prog.code=code;
    prog.code_len=n/NF_INSTR_BYTES;
    prog.mem=mem;
    prog.mem_size=mem_size;
    prog.granted=granted;
    prog.granted_len=64;
    prog.host=&NfTestHost;
    prog.host_ctx=&world;
    prog.host_io=&NfTestHostIo;
    prog.io_buf=nf_test_io_buf;
    prog.io_cap=NF_TEST_IO_CAP;
    prog.modules=modules;
    MemSet(&st,0,sizeof(nf_state));
    st.fuel=fuel;
    st.status=NF_RUNNING;
    while (st.status==NF_RUNNING)
      nf_step(&prog,&st);

    hash=0xCBF29CE484222325;
    for (j=0;j<mem_size;j++)
      hash=(hash^mem[j])*1099511628211;
    Free(mem);

    out[0]=0;
    q=NfCatU64(out,st.status);
    *q++=' ';
    *q=0;
    NfCatU64(out,st.halt_code);
    NfCat(out," ");
    NfCatU64(out,st.pc);
    NfCat(out," ");
    NfCatU64(out,st.fuel);
    NfCat(out," ");
    NfCatU64(out,world);
    for (r=0;r<NF_NUM_REGS;r++) {
      NfCat(out," ");
      NfCatU64(out,st.regs[r]);
    }
    NfCat(out," ");
    NfCatU64(out,hash);
    NfSerStr(out);
    NfSerPut('\n');
    count++;
    if (!(count%250))
      "%d vectors\n",count;
  }
  Free(code);
  Free(text);
  return count;
}
