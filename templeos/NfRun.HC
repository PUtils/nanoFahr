// nfrun for TempleOS: loads a .nfb file and runs it on the VM of NfVm.HC. Written by hand: this is the host's side, which
// reads a file and talks to the screen, and has nothing to share with the C runner but what it decides. See docs/templeos.md.
//
//   #include "NfFloat"  #include "NfVm"  #include "NfRun"
//   NfRun("FIB.NFB");                   runs it, as nfrun does with no options
//   NfRun("HELLO.NFB", 1 << 1);         with capability 1 allowed, as nfrun --allow 1
//
// It decides what hol/vm/nfrun.pnk decides, in its order: the file is parsed against nfrun's limits (fuel 10^9, 64 MiB of
// memory, 64 KiB of I/O, a capability table of 16, the f64 module), refused unless every capability it asks for is allowed,
// then laid out, its data and then zeros, and run from pc 0 with zero registers. It ends as nfrun's @done does: halted with a
// value, whose low byte is nfrun's exit status; stopped by a trap or by running out of fuel; or refused. The capabilities are
// nfrun's: 1 writes its input, 2 reads, and as there is no standard input here, reads nothing.
//
// What it prints goes to the screen and to the first serial port, which is how a test on the host reads it.

#define NF_RUN_TABLE_LEN	16
#define NF_RUN_HEADER_BYTES	56
#define NF_RUN_FUEL		1000000000
#define NF_COM1			0x3F8

U0 NfSerPut(U8 c)
{
  I64 spin=0;
  while (!(InU8(NF_COM1+5) & 0x20))	// until the transmitter is empty
    spin++;
  OutU8(NF_COM1,c);
}

U0 NfSerStr(U8 *s)
{
  while (*s) {
    NfSerPut(*s);
    s++;
  }
}

// A line to the screen and the serial port. No $$ ever reaches the screen: the terminal would read it as DolDoc.
U0 NfSay(U8 *s)
{
  U8 *p=s;
  while (*p) {
    if (*p!='$$')
      PutChars(*p);
    p++;
  }
  '\n';
  NfSerStr(s);
  NfSerPut('\n');
}

// Appends v in decimal, as an unsigned 64-bit number: HolyC's Print has no format for the top half of U64.
U8 *NfCatU64(U8 *d,U64 v)
{
  U8 tmp[24];
  I64 n=0;
  while (*d)
    d++;
  do {
    tmp[n++]='0'+v%10;
    v=v/10;
  } while (v);
  while (n>0)
    *d++=tmp[--n];
  *d=0;
  return d;
}

U8 *NfCat(U8 *d,U8 *s)
{
  while (*d)
    d++;
  while (*s)
    *d++=*s++;
  *d=0;
  return d;
}

// nfrun's capability 1 writes its input to the output; 2 reads up to the limit from the input, and there is none.
U64 NfRunHost(U8 *ctx,U32 cap,U64 a0,U64 a1)
{
  no_warn ctx,cap,a0,a1;
  return 0;
}

U64 NfRunHostIo(U8 *ctx,U32 cap,U64 arg,U8 *buf,U64 in_len,U64 out_limit,U64 *out_len)
{
  U64 i;
  no_warn ctx,arg,out_limit;
  *out_len=0;
  if (cap==1) {
    for (i=0;i<in_len;i++) {
      NfSerPut(buf[i]);
      if (buf[i]!='$$')
	PutChars(buf[i]);
    }
    return in_len;
  }
  return 0;
}

// Why a file was refused, as nfrun says it.
U8 *NfRefusal(I64 r)
{
  switch (r) {
    case 1: return "shorter than a header";
    case 2: return "not a .nfb file";
    case 3: return "a version this build cannot run";
    case 4: return "asks for more than the limits allow";
    case 5: return "more data than memory";
    case 6: return "its sections do not fill the file exactly";
    case 7: return "its capabilities are not strictly increasing";
    case 8: return "it requests a capability that was not allowed";
    case 9: return "it needs a module this host does not offer";
  }
  return "unknown error";
}

U8 *NfStatusName(I64 s)
{
  switch (s) {
    case 2: return "jump outside the code";
    case 3: return "illegal instruction";
    case 4: return "memory access out of bounds";
    case 5: return "division by zero";
    case 6: return "capability not held";
    case 7: return "out of fuel";
    case 8: return "transfer larger than the I/O buffer";
    case 9: return "host fault";
  }
  return "unknown status";
}

// The registers and a hash of memory after a run, in the line web/test/files.c prints, so a test can compare them.
U0 NfRunState(U8 *line,nf_state *s,U8 *mem,U64 mem_size)
{
  U64 h=0xCBF29CE484222325,j;
  I64 r;
  for (r=0;r<NF_NUM_REGS;r++) {
    NfCat(line," ");
    NfCatU64(line,s->regs[r]);
  }
  for (j=0;j<mem_size;j++)
    h=(h^mem[j])*1099511628211;
  NfCat(line," ");
  NfCatU64(line,h);
}

// Runs the .nfb file at path with the capabilities in allow (bit c for capability c) and fuel steps at most. Returns what
// nfrun exits with: the halt value's low byte, 125 for a refused file, 126 for a trap or running out of fuel, 2 if the file
// cannot be read, 3 if it does not fit. tag, if given, leads a line in web/test/files.c's form for a test to compare.
I64 NfRun(U8 *path,I64 allow=0,U64 fuel=NF_RUN_FUEL,U8 *tag=NULL)
{
  I64 size=0,r,i,ret;
  U8 *file,*mem,*io,*granted,*p,line[1024];
  U64 cap,steps=0;
  F64 t0;
  nf_limits lim;
  nf_image img;
  nf_prog prog;
  nf_state st;

  file=FileRead(path,&size);
  if (!file) {
    StrPrint(line,"%s: cannot read it",path);
    NfSay(line);
    return 2;
  }
  lim.max_code=0xFFFFFFFFFFFFFFFF;
  lim.max_mem=64<<20;
  lim.max_io=64<<10;
  lim.max_caps=NF_RUN_TABLE_LEN;
  lim.allow_modules=NF_MODULES_BUILT;
  line[0]=0;
  if (tag) {
    NfCat(line,tag);
    NfCat(line," ");
  }
  r=nf_parse(file,size,&lim,&img);
  if (r==NF_FILE_OK) {
    for (i=0;i<img.cap_count;i++) {	// as nfrun.pnk's grant: every capability asked for, or none
      p=file+NF_RUN_HEADER_BYTES+4*i;
      cap=p[0]|p[1]<<8|p[2]<<16|p[3]<<24;
      if (cap>=NF_RUN_TABLE_LEN || !(allow>>cap&1))
	r=NF_FILE_DENIED;
    }
  }
  if (r!=NF_FILE_OK) {
    if (tag) {
      NfCat(line,"1 ");
      NfCatU64(line,r);
      NfCat(line," 0 0 0");
      NfSay(line);
    }
    StrPrint(line,"%s: refused: %s",path,NfRefusal(r));
    NfSay(line);
    Free(file);
    return 125;
  }
  mem=MAlloc(img.mem_size+8);
  io=MAlloc(img.io_cap+8);
  granted=CAlloc(NF_RUN_TABLE_LEN);
  if (!mem || !io || !granted) {
    StrPrint(line,"%s: does not fit in this machine's memory",path);
    NfSay(line);
    Free(file);
    return 3;
  }
  for (i=0;i<img.cap_count;i++) {
    p=file+NF_RUN_HEADER_BYTES+4*i;
    granted[p[0]|p[1]<<8|p[2]<<16|p[3]<<24]=1;
  }
  MemCpy(mem,file+img.data_off,img.data_len);
  MemSet(mem+img.data_len,0,img.mem_size-img.data_len);
  prog.code=file+img.code_off;
  prog.code_len=img.code_len;
  prog.mem=mem;
  prog.mem_size=img.mem_size;
  prog.granted=granted;
  prog.granted_len=NF_RUN_TABLE_LEN;
  prog.host=&NfRunHost;
  prog.host_ctx=NULL;
  prog.host_io=&NfRunHostIo;
  prog.io_buf=io;
  prog.io_cap=img.io_cap;
  prog.modules=img.modules;
  MemSet(&st,0,sizeof(nf_state));
  st.fuel=fuel;
  st.status=NF_RUNNING;

  t0=tS;
  while (st.status==NF_RUNNING) {
    nf_step(&prog,&st);
    steps++;
  }

  if (tag) {
    NfCat(line,"0 ");
    NfCatU64(line,st.status);
    NfCat(line," ");
    if (st.status==NF_HALTED)
      NfCatU64(line,st.halt_code);
    else
      NfCat(line,"0");
    NfCat(line," ");
    NfCatU64(line,st.pc);
    NfCat(line," 0");	// the host calls: nfrun's capabilities do not count them
    NfRunState(line,&st,mem,img.mem_size);
    NfSay(line);
  }
  if (st.status==NF_HALTED) {
    ret=st.halt_code&255;
    StrPrint(line,"%s: halted, value ",path);
    NfCatU64(line,st.halt_code);
    StrPrint(line+StrLen(line),", exit status %d; %d steps in %d ms",ret,steps,ToI64((tS-t0)*1000));
  } else {
    ret=126;
    StrPrint(line,"%s: stopped at instruction ",path);
    NfCatU64(line,st.pc);
    StrPrint(line+StrLen(line),": %s",NfStatusName(st.status));
  }
  NfSay(line);
  Free(granted);
  Free(io);
  Free(mem);
  Free(file);
  return ret;
}
