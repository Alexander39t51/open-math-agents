// Direct search for the least witness m (m + n | sigma(m n)) for every even n = 2^a R in [lo, hi]
// with 2^a not dividing sigma(R)  ("class (d)": the n the Goldbach witness cannot reach).
// usage: classd_brute lo hi [all]     (memory: 2 * hi bytes; "all" = every n, not only class (d))
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static uint32_t *spf; // for odd x: spf[x>>1]
static inline u64 sigpp(u64 p,int e){ u64 s=1,t=1; for(int i=0;i<e;i++){t*=p; s+=t;} return s; }
int main(int argc,char**argv){
  u64 lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10); int all=argc>3;
  spf=calloc(hi/2+2,sizeof(uint32_t));
  for(u64 i=3;i<=hi;i+=2) if(!spf[i>>1]){ spf[i>>1]=i; if(i*i<=hi) for(u64 j=i*i;j<=hi;j+=2*i) if(!spf[j>>1]) spf[j>>1]=i; }
  u64 cnt=0, maxm=0, argmax=0, fails=0, big=0, summ=0;
  for(u64 n=lo;n<=hi;n++){
    u64 pn[16]; int en[16]; u64 sn[16]; int k=0;
    u64 x=n; int a=0; while(!(x&1)){x>>=1;a++;}
    u64 R=x, sR=1;
    while(x>1){ u64 p=spf[x>>1]; int e=0; while(x%p==0){x/=p;e++;} pn[k]=p; en[k]=e; sn[k]=sigpp(p,e); sR*=sn[k]; k++; }
    if(!all){ if(a==0) continue; if(sR%((u64)1<<a)==0) continue; }
    cnt++;
    u64 s2=sigpp(2,a); u64 found=0;
    for(u64 m=1;m<=hi;m++){
      u64 D=m+n; u128 prod=1;
      u64 y=m; int f=0; while(!(y&1)){y>>=1;f++;}
      prod = f? sigpp(2,a+f)%D : s2%D;
      for(int i=0;i<k;i++){
        u64 p=pn[i];
        if(y%p==0){ int g=0; while(y%p==0){y/=p;g++;} prod=prod*(sigpp(p,en[i]+g)%D)%D; }
        else prod=prod*(sn[i]%D)%D;
      }
      while(y>1){ u64 p=spf[y>>1]; int g=0; while(y%p==0){y/=p;g++;} prod=prod*(sigpp(p,g)%D)%D; }
      if(prod==0){found=m;break;}
    }
    if(!found){fails++; printf("NO WITNESS up to %llu for n=%llu\n",(unsigned long long)hi,(unsigned long long)n); fflush(stdout);}
    else { summ+=found; if(found>maxm){maxm=found;argmax=n;} if(found>n){big++; printf("a(n) > n: n=%llu m=%llu\n",(unsigned long long)n,(unsigned long long)found);} }
    if(cnt%500000==0){ printf("n=%llu: %llu numbers, fails %llu, max least witness %llu at n=%llu, mean %.1f\n",(unsigned long long)n,(unsigned long long)cnt,(unsigned long long)fails,(unsigned long long)maxm,(unsigned long long)argmax,(double)summ/cnt); fflush(stdout);}
  }
  printf("[%llu,%llu]%s: %llu numbers, without witness %llu, max least witness %llu at n=%llu, mean %.1f, a(n)>n: %llu\n",(unsigned long long)lo,(unsigned long long)hi,all?" all n":" class (d)",(unsigned long long)cnt,(unsigned long long)fails,(unsigned long long)maxm,(unsigned long long)argmax,(double)summ/cnt,(unsigned long long)big);
  return 0;
}
