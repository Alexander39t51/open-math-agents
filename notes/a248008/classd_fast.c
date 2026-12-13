// Class (d): even n = 2^a R (R odd) with b = v_2(sigma(R)) < a, for all n <= LIM.
// For each such n, try the simplest certificate (under_merge_g with K = 1, all odd primes unmerged):
//   for some 0 <= j <= b:  D = 2^j * [ (2^(a+j+1) - 1) * sigma(R) / 2^b ] with every prime of R removed,
//   and D > n.  Then m = D - n is a witness: v_2(m) = j (as j < a), gcd(m, R) = 1, so
//   sigma(m n) = (2^(a+j+1) - 1) sigma(R) sigma(m / 2^j), a multiple of D.
// The n with no such D are written to OUT as lines "a p1 e1 p2 e2 ..." (odd part factored) for
// the general certificate search.   usage: classd_fast LIM OUT [LO [SAMPLE]]   (every SAMPLE-th simple case is written to OUT.sample as "n D" for a direct check)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
#define SEG (1u<<16)
#define MAXF 10
static uint32_t rem_[SEG]; static u64 sig_[SEG]; static uint8_t nf_[SEG];
static uint32_t fp_[SEG][MAXF]; static uint8_t fe_[SEG][MAXF];
int main(int argc,char**argv){
  u64 LIM=strtoull(argv[1],0,10); FILE*out=fopen(argv[2],"w"); u64 LO= argc>3? strtoull(argv[3],0,10):1; u64 SAMPLE= argc>4? strtoull(argv[4],0,10):0; char sn[4096]; snprintf(sn,sizeof sn,"%s.sample",argv[2]); FILE*smp= SAMPLE? fopen(sn,"w"):0;
  u64 RMAX=LIM/2; if(!(RMAX&1)) RMAX--;
  u64 sq=1; while(sq*sq<=RMAX) sq++;
  uint8_t*sv=calloc(sq+1,1); uint32_t*pr=malloc(sizeof(uint32_t)*(sq/2+10)); int np=0;
  for(u64 i=3;i<=sq;i+=2) if(!sv[i]){ pr[np++]=i; for(u64 j=i*i;j<=sq;j+=2*i) sv[j]=1; }
  u64 total=0, simple=0, hard=0; u64 byj[4]={0,0,0,0};
  for(u64 base=1; base<=RMAX; base+=2ull*SEG){            // odd numbers base, base+2, ...
    u64 cnt=SEG; if(base+2*(cnt-1)>RMAX) cnt=(RMAX-base)/2+1;
    for(u64 i=0;i<cnt;i++){ rem_[i]=(uint32_t)(base+2*i); sig_[i]=1; nf_[i]=0; }
    u64 top=base+2*(cnt-1);
    for(int k=0;k<np;k++){
      u64 p=pr[k]; if(p*p>top) break;
      u64 first=((base+p-1)/p)*p; if(!(first&1)) first+=p;
      for(u64 x=first;x<=top;x+=2*p){
        u64 i=(x-base)/2; uint32_t r=rem_[i]; int e=0; u64 s=1,t=1;
        while(r%p==0){ r/=p; e++; t*=p; s+=t; }
        rem_[i]=r; sig_[i]*=s; fp_[i][nf_[i]]=(uint32_t)p; fe_[i][nf_[i]]=(uint8_t)e; nf_[i]++;
      }
    }
    for(u64 i=0;i<cnt;i++){
      u64 R=base+2*i;
      if(rem_[i]>1){ sig_[i]*=(u64)rem_[i]+1; fp_[i][nf_[i]]=rem_[i]; fe_[i][nf_[i]]=1; nf_[i]++; }
      u64 sg=sig_[i]; int b=__builtin_ctzll(sg); u64 os=sg>>b;
      for(int k=0;k<nf_[i];k++){ u64 p=fp_[i][k]; while(os%p==0) os/=p; }
      for(int a=b+1; (R<<a)<=LIM && a<40; a++){
        u64 n=R<<a; if(n<LO) continue; total++;
        int ok=0;
        for(int j=b;j>=0;j--){
          u64 M=((u64)1<<(a+j+1))-1;
          if(((u128)M*os<<j) <= (u128)n) break;          // even without removals too small; smaller j is worse
          for(int k=0;k<nf_[i];k++){ u64 p=fp_[i][k]; while(M%p==0) M/=p; }
          if(((u128)M*os<<j) > (u128)n){ ok=1; byj[(b-j)>3?3:(b-j)]++; if(smp && total%SAMPLE==0){ u128 D=(u128)M*os<<j; if(D<((u128)1<<63)) fprintf(smp,"%llu %llu\n",(unsigned long long)n,(unsigned long long)D); } break; }
        }
        if(ok) simple++;
        else { hard++; fprintf(out,"%d",a); for(int k=0;k<nf_[i];k++) fprintf(out," %u %u",fp_[i][k],fe_[i][k]); fputc('\n',out); }
      }
    }
  }
  fclose(out); if(smp) fclose(smp);
  printf("class (d) n in [%llu,%llu]: %llu; simple certificate: %llu (j = b: %llu, b-1: %llu, b-2: %llu, lower: %llu); written for the general search: %llu\n",
    (unsigned long long)LO,(unsigned long long)LIM,(unsigned long long)total,(unsigned long long)simple,
    (unsigned long long)byj[0],(unsigned long long)byj[1],(unsigned long long)byj[2],(unsigned long long)byj[3],(unsigned long long)hard);
  return 0;
}
