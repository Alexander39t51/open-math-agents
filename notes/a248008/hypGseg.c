// Hypothesis G, segmented: every odd n in [lo, hi] has n - 1 = p + q, p != q primes not dividing n.
// usage: hypGseg lo hi     (memory: a few MB)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef uint64_t u64;
#define SEG (1u<<23)          // numbers per segment
#define BACK (1u<<17)         // overlap kept below the segment (p up to BACK)
int main(int argc,char**argv){
  u64 lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10);
  if(lo<23) lo=23; if(!(lo&1)) lo++;
  u64 r=(u64)sqrt((double)hi)+2;
  uint8_t*sm=calloc(r+1,1); uint32_t*bp=malloc(sizeof(uint32_t)*(r/2+10)); int nb=0;
  for(u64 i=2;i<=r;i++){ if(!sm[i]){ if(i>2) bp[nb++]=i; for(u64 j=i*i;j<=r;j+=i) sm[j]=1; } }
  // small primes p used in the search: odd primes below BACK
  uint32_t*sp=malloc(sizeof(uint32_t)*20000); int ns=0;
  for(int i=0;i<nb&&bp[i]<BACK&&ns<20000;i++) sp[ns++]=bp[i];
  uint8_t*w=malloc((SEG+BACK)/2+8); // odd numbers of [base, base+SEG+BACK): index (x-base)/2, base odd
  u64 fails=0, maxp=0, argmax=0, done=0;
  for(u64 s=lo; s<=hi; s+=SEG){
    u64 base=(s>BACK+3)? s-BACK : 3; if(!(base&1)) base--; 
    u64 top=s+SEG; // exclusive
    u64 len=(top-base+1)/2;
    memset(w,0,len);
    for(int i=0;i<nb;i++){
      u64 p=bp[i]; if(p*p>=top) break;
      u64 st=(base+p-1)/p*p; if(st<p*p) st=p*p; if(!(st&1)) st+=p;
      for(u64 j=(st-base)/2;j<len;j+=p) w[j]=1;
    }
    u64 e=top-1; if(e>hi) e=hi;
    for(u64 n=s;n<=e;n+=2){
      u64 N=n-1; int ok=0;
      for(int k=0;k<ns;k++){
        u64 p=sp[k]; if(2*p>=N) break;
        u64 q=N-p; if(q<base) break;
        if(w[(q-base)/2]) continue;
        if(n%p==0||n%q==0) continue;
        ok=1; if(p>maxp){maxp=p;argmax=n;} break;
      }
      if(!ok){fails++; if(fails<20){printf("FAIL n=%llu\n",(unsigned long long)n);fflush(stdout);}}
    }
    done++;
    if(done%1200==0){printf("up to %llu: fails %llu, max p %llu at n=%llu\n",(unsigned long long)e,(unsigned long long)fails,(unsigned long long)maxp,(unsigned long long)argmax);fflush(stdout);}
  }
  printf("odd n in [%llu,%llu]: fails %llu; largest least prime p used: %llu at n=%llu\n",(unsigned long long)lo,(unsigned long long)hi,(unsigned long long)fails,(unsigned long long)maxp,(unsigned long long)argmax);
  return 0;
}
