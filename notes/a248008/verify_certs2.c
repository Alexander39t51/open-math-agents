// Reads lines "n D1 D2 ..." (candidate values of m + n).  For each n checks directly that some
// m = D - n > 0 satisfies D | sigma(m n): m and n are factored completely (trial division, then
// Miller-Rabin and Pollard rho, 64 bit).  If no candidate works (or all exceed 64 bits), searches
// m = 1, 2, ... up to SEARCH.   usage: verify_certs2 file [SEARCH]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static inline u64 mulmod(u64 a,u64 b,u64 m){ return (u64)((u128)a*b%m); }
static u64 powmod(u64 a,u64 e,u64 m){ u64 r=1%m; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1; } return r; }
static int isprime(u64 n){
  if(n<2) return 0;
  static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){ if(n%sp[i]==0) return n==sp[i]; }
  u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){ u64 x=powmod(sp[i],d,n); if(x==1||x==n-1) continue; int c=0;
    for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){c=1;break;} } if(!c) return 0; }
  return 1;
}
static u64 gcd(u64 a,u64 b){ while(b){u64 t=a%b;a=b;b=t;} return a; }
static u64 rho(u64 n){
  if(!(n&1)) return 2;
  for(u64 c=1;;c++){ u64 x=2,y=2,d=1;
    while(d==1){ x=(mulmod(x,x,n)+c)%n; y=(mulmod(y,y,n)+c)%n; y=(mulmod(y,y,n)+c)%n; d=gcd(x>y?x-y:y-x,n); }
    if(d!=n) return d; }
}
static int nf; static u64 fp[80]; static int fe[80];
static void addf(u64 p,int e){ for(int i=0;i<nf;i++) if(fp[i]==p){fe[i]+=e;return;} fp[nf]=p; fe[nf]=e; nf++; }
static void fac_big(u64 x){ if(x==1) return; if(isprime(x)){addf(x,1);return;} u64 d=rho(x); fac_big(d); fac_big(x/d); }
static void factor(u64 x){
  for(u64 p=2;p<2000&&p*p<=x;p+=(p==2?1:2)){ if(x%p==0){ int e=0; while(x%p==0){x/=p;e++;} addf(p,e);} }
  fac_big(x);
}
static u64 sigmod(u64 D){
  u64 prod=1%D;
  for(int i=0;i<nf;i++){ u64 s=1%D,t=1%D; u64 pm=fp[i]%D; for(int k=0;k<fe[i];k++){ t=mulmod(t,pm,D); s=(s+t)%D; } prod=mulmod(prod,s,D); }
  return prod;
}
int main(int argc,char**argv){
  u64 SEARCH= argc>2? strtoull(argv[2],0,10):3000000;
  FILE*f=fopen(argv[1],"r"); char*line=malloc(1<<16);
  u64 tot=0, bycert=0, bysearch=0, fail=0, toobig=0, maxsearch=0, nocand=0;
  while(fgets(line,1<<16,f)){
    char*q=line; u64 n=strtoull(q,&q,10); if(!n) continue; tot++;
    int ok=0, any=0;
    while(1){
      while(*q==' ') q++;
      if(*q<'0'||*q>'9') break;
      int len=0; while(q[len]>='0'&&q[len]<='9') len++;
      any=1;
      if(len>19){ toobig++; q+=len; continue; }
      u64 D=strtoull(q,&q,10);
      if(D<=n) continue; u64 m=D-n;
      nf=0; factor(n); factor(m);
      if(sigmod(D)==0){ok=1;break;}
    }
    if(ok){bycert++;continue;}
    if(!any) nocand++;
    u64 found=0;
    for(u64 m=1;m<=SEARCH;m++){ nf=0; factor(n); factor(m); if(sigmod(m+n)==0){found=m;break;} }
    if(found){bysearch++; if(found>maxsearch) maxsearch=found; printf("n=%llu: no certificate worked, direct search gives m=%llu\n",(unsigned long long)n,(unsigned long long)found);}
    else {fail++; printf("FAIL n=%llu\n",(unsigned long long)n);}
    fflush(stdout);
  }
  printf("%llu numbers: %llu verified by certificate, %llu by direct search (max m %llu; %llu had no candidate), %llu failed, %llu candidates skipped as too big\n",
    (unsigned long long)tot,(unsigned long long)bycert,(unsigned long long)bysearch,(unsigned long long)maxsearch,(unsigned long long)nocand,(unsigned long long)fail,(unsigned long long)toobig);
  return 0;
}
