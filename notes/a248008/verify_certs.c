// Reads lines "n D1 D2 ..." (candidate values of m + n).  For each n checks that some m = D - n > 0
// satisfies D | sigma(m n); if no candidate works, searches m = 1, 2, ... up to SEARCH directly.
// usage: verify_certs file [SEARCH]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
#define PMAX 4000000
static uint32_t *pr; static int np;
static u64 mulmod(u64 a,u64 b,u64 m){ return (u64)((u128)a*b%m); }
// sigma(x) mod D for x given as product m * n: accumulate prime exponents of both
static int nf; static u64 fp[64]; static int fe[64];
static void addf(u64 p,int e){ for(int i=0;i<nf;i++) if(fp[i]==p){fe[i]+=e;return;} fp[nf]=p; fe[nf]=e; nf++; }
static void factor(u64 x){
  for(int i=0;i<np;i++){ u64 p=pr[i]; if(p*p>x) break; if(x%p==0){ int e=0; while(x%p==0){x/=p;e++;} addf(p,e);} }
  if(x>1) addf(x,1);   // x is prime if x < PMAX^2 = 1.6e13 (checked by caller)
}
static u64 sigmod(u64 D){
  u64 prod=1%D;
  for(int i=0;i<nf;i++){ u64 s=1%D,t=1; u64 pm=fp[i]%D; for(int k=0;k<fe[i];k++){ t=mulmod(t,pm,D); s=(s+t)%D; } prod=mulmod(prod,s,D); }
  return prod;
}
int main(int argc,char**argv){
  u64 SEARCH= argc>2? strtoull(argv[2],0,10):3000000;
  uint8_t*sv=calloc(PMAX+1,1); pr=malloc(sizeof(uint32_t)*300000); np=0;
  for(u64 i=2;i<=PMAX;i++){ if(!sv[i]){ pr[np++]=i; for(u64 j=i*i;j<=PMAX;j+=i) sv[j]=1; } }
  FILE*f=fopen(argv[1],"r"); char*line=malloc(1<<16);
  u64 tot=0, bycert=0, bysearch=0, fail=0, toobig=0, maxsearch=0;
  while(fgets(line,1<<16,f)){
    char*q=line; u64 n=strtoull(q,&q,10); if(!n) continue; tot++;
    int ok=0;
    while(1){
      char*q2; u64 D=strtoull(q,&q2,10); if(q2==q) break; q=q2;
      if(D<=n) continue; u64 m=D-n;
      if(m>=(u64)PMAX*PMAX){toobig++; continue;}
      nf=0; factor(n); factor(m);
      if(sigmod(D)==0){ok=1;break;}
    }
    if(ok){bycert++;continue;}
    u64 found=0;
    for(u64 m=1;m<=SEARCH;m++){ nf=0; factor(n); factor(m); if(sigmod(m+n)==0){found=m;break;} }
    if(found){bysearch++; if(found>maxsearch) maxsearch=found; printf("n=%llu: no certificate worked, direct search gives m=%llu\n",(unsigned long long)n,(unsigned long long)found);}
    else {fail++; printf("FAIL n=%llu\n",(unsigned long long)n);}
    fflush(stdout);
  }
  printf("%llu numbers: %llu verified by certificate, %llu by direct search (max m %llu), %llu failed, %llu candidates skipped as too big\n",
    (unsigned long long)tot,(unsigned long long)bycert,(unsigned long long)bysearch,(unsigned long long)maxsearch,(unsigned long long)fail,(unsigned long long)toobig);
  return 0;
}
