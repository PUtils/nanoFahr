/* Measurement-only reference interpreter of a .nfb, counting dynamic executions per opcode.
   Not proved; a cross-check of op mix against the HOL VM via the halt value. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static uint8_t *slurp(const char*p,uint64_t*n){FILE*f=fopen(p,"rb");if(!f){perror(p);exit(2);}fseek(f,0,SEEK_END);*n=ftell(f);fseek(f,0,SEEK_SET);uint8_t*b=malloc(*n);if(fread(b,1,*n,f)!=*n)exit(2);fclose(f);return b;}
static uint64_t rd64(const uint8_t*p){uint64_t v=0;for(int i=0;i<8;i++)v|=(uint64_t)p[i]<<(8*i);return v;}
static uint32_t rd32(const uint8_t*p){return p[0]|p[1]<<8|p[2]<<16|(uint32_t)p[3]<<24;}
int main(int argc,char**argv){
  for(int ai=1;ai<argc;ai++){
    uint64_t len; uint8_t*f=slurp(argv[ai],&len);
    uint64_t n=rd64(f+8), m=rd64(f+16), caps=rd64(f+32);
    const uint8_t*code=f+56+4*caps;
    uint64_t r[16]={0}; uint64_t pc=0; uint64_t cnt[256]={0}; uint64_t steps=0;
    uint8_t*mem=calloc(1,m?m:1);
    int status=0; uint64_t halt=0;
    while(1){
      if(pc>=n){status=2;break;}
      const uint8_t*ins=code+8*pc; uint8_t op=ins[0],a=ins[1],b=ins[2],c=ins[3];
      uint32_t imm=rd32(ins+4); int64_t simm=(int32_t)imm; uint64_t ea;
      cnt[op]++; steps++;
      switch(op){
        case 1: halt=r[a]; status=1; goto done;
        case 2: r[a]=(uint64_t)(int64_t)(int32_t)imm; pc++; break;
        case 3: r[a]=r[b]; pc++; break;
        case 16: r[a]=r[b]+r[c]; pc++; break;
        case 17: r[a]=r[b]-r[c]; pc++; break;
        case 18: r[a]=r[b]*r[c]; pc++; break;
        case 19: r[a]=r[b]&r[c]; pc++; break;
        case 20: r[a]=r[b]|r[c]; pc++; break;
        case 21: r[a]=r[b]^r[c]; pc++; break;
        case 22: r[a]=r[b]<<(r[c]&63); pc++; break;
        case 23: r[a]=r[b]>>(r[c]&63); pc++; break;
        case 24: r[a]=(r[b]<r[c])?1:0; pc++; break;
        case 25: r[a]=(r[b]==r[c])?1:0; pc++; break;
        case 28: r[a]=((int64_t)r[b]<(int64_t)r[c])?1:0; pc++; break;
        case 32: ea=r[b]+(uint64_t)simm; r[a]=mem[ea]; pc++; break;
        case 33: ea=r[b]+(uint64_t)simm; r[a]=rd64(mem+ea); pc++; break;
        case 36: ea=r[b]+(uint64_t)simm; r[a]=mem[ea]|mem[ea+1]<<8; pc++; break;
        case 37: ea=r[b]+(uint64_t)simm; r[a]=rd32(mem+ea); pc++; break;
        case 34: ea=r[b]+(uint64_t)simm; mem[ea]=(uint8_t)r[a]; pc++; break;
        case 35: ea=r[b]+(uint64_t)simm; for(int i=0;i<8;i++)mem[ea+i]=(uint8_t)(r[a]>>(8*i)); pc++; break;
        case 38: ea=r[b]+(uint64_t)simm; mem[ea]=(uint8_t)r[a]; mem[ea+1]=(uint8_t)(r[a]>>8); pc++; break;
        case 39: ea=r[b]+(uint64_t)simm; for(int i=0;i<4;i++)mem[ea+i]=(uint8_t)(r[a]>>(8*i)); pc++; break;
        case 48: pc=imm; break;
        case 49: if(r[a]!=0) pc=imm; else pc++; break;
        case 50: r[a]=pc+1; pc=imm; break;
        case 51: pc=r[a]; break;
        default: status=3; halt=op; goto done;
      }
    }
    done:
    printf("%s steps=%llu halt=%llu status=%d\n  ",argv[ai],(unsigned long long)steps,(unsigned long long)halt,status);
    const char*nm[256]={0}; nm[1]="halt";nm[2]="li";nm[3]="mov";nm[16]="add";nm[17]="sub";nm[18]="mul";nm[19]="and";nm[20]="or";nm[21]="xor";nm[22]="shl";nm[23]="shr";nm[24]="ltu";nm[25]="eq";nm[28]="slt";nm[32]="ld8";nm[33]="ld64";nm[36]="ld16";nm[37]="ld32";nm[34]="st8";nm[35]="st64";nm[38]="st16";nm[39]="st32";nm[48]="jmp";nm[49]="bnz";nm[50]="jal";nm[51]="jr";
    for(int o=0;o<256;o++) if(cnt[o]) printf("%s=%llu ",nm[o]?nm[o]:"?",(unsigned long long)cnt[o]);
    printf("\n");
    free(mem); free(f);
  }
  return 0;
}
