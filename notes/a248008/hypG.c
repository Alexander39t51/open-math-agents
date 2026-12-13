// Hypothesis G: every even N >= 22 is p + q with primes p != q not dividing N + 1.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  uint64_t L=strtoull(argv[1],0,10);
  uint8_t*s=calloc(L/16+2,1); // bit i <-> odd number 2i+1 composite
  #define COMP(x) (s[(x)>>4]>>(((x)>>1)&7)&1)
  #define SET(x) (s[(x)>>4]|=1<<(((x)>>1)&7))
  for(uint64_t i=3;i*i<=L;i+=2) if(!COMP(i)) for(uint64_t j=i*i;j<=L;j+=2*i) SET(j);
  uint32_t*pr=malloc(sizeof(uint32_t)*100000); int np=0;
  for(uint64_t i=3;np<100000&&i<=L;i+=2) if(!COMP(i)) pr[np++]=i;
  uint64_t fails=0; int maxidx=0; uint64_t argmax=0;
  for(uint64_t n=23;n<=L;n+=2){
    uint64_t N=n-1; int ok=0;
    for(int k=0;k<np;k++){
      uint64_t p=pr[k]; if(2*p>=N) break;
      uint64_t q=N-p;
      if(COMP(q)) continue;
      if(n%p==0||n%q==0) continue;
      ok=1; if(k>maxidx){maxidx=k;argmax=n;} break;
    }
    if(!ok){fails++; if(fails<20) printf("FAIL n=%llu\n",(unsigned long long)n);}
  }
  printf("odd n in [23,%llu]: fails %llu; largest least prime p used: %u at n=%llu\n",(unsigned long long)L,(unsigned long long)fails,pr[maxidx],(unsigned long long)argmax);
  return 0;
}
