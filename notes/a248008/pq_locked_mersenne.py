# Mersenne-locked stress family: q | 2^N - 1 (q found by trial division), p an odd prime factor of
# q+1 or of 2^N - 1 or of 2^(N-1) - 1, and every a for which q kills one of the rows 0..5.
import sys
from pq_mod import setup, v2
from pq_proof import check
NM=int(sys.argv[1]); QB=int(sys.argv[2])
def primes_upto(N):
    s=bytearray([1])*(N+1); s[0]=s[1]=0
    for i in range(2,int(N**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(3,N+1) if s[i]]
P=primes_upto(QB); Pset=set(P)
def pf(x):
    r=[]; 
    for p in P:
        if p*p>x: break
        if x%p==0:
            r.append(p)
            while x%p==0: x//=p
    if x>1 and x%2: r.append(x)
    return [p for p in r if p%2]
F={}
for N in range(2,NM+1):
    x=2**N-1; F[N]=[p for p in P if p<QB and pow(2,N,p)==1]
cnt={}; ex=[]; seen=set()
for N in range(3,NM+1):
    for q in F[N]:
        ps=set(pf(q+1))|set(F[N])|set(F[N-1])|set(F.get(N+1,[]))|{3,5,7,17}
        for p in ps:
            if p==q: continue
            p1,q1=min(p,q),max(p,q); b=v2((p1+1)*(q1+1)); S=None
            for jq in range(0,7):
                a=N-1-jq
                if a<=b or (a,p1,q1) in seen: continue
                seen.add((a,p1,q1))
                if S is None: S=setup(p1,q1)
                r=check(a,p1,q1,S); cnt[r]=cnt.get(r,0)+1
                if r.startswith('FAIL') or r.endswith('?'): ex.append((r,a,p1,q1))
for k in sorted(cnt): print('  %-12s %9d'%(k,cnt[k]))
print('total',sum(cnt.values()),'failures',len(ex),ex[:10])
