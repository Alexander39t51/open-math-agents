# The certificate named by the proof is a real witness: m + n | sigma(m n), checked by factoring m.
import random, sys
from pq_mod import setup, v2
from pq_proof import prove, cert_ok, primes_upto, ordm
from pq_adv import is_prime
def sigma_mod(f,D):
    s=1
    for p,e in f.items(): s=s*((pow(p,e+1,D*(p-1))-1)//(p-1))%D
    return s
def factor(n):
    f={}; d=2
    while d*d<=n and d<3000000:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1 if d==2 else 2
    if n>1:
        if d*d<=n and not is_prime(n): return None
        f[n]=f.get(n,0)+1
    return f
def witness(a,p,q):
    lab,cand=prove(a,p,q)
    if cand is None: return lab,None
    S=setup(p,q)
    for (K,j,mul,div) in cand:
        if cert_ok(a,p,q,S,K,j,mul,div):
            u0=[s for s in S if s[0]==K][0][3]
            D=2**j*(2**(a+j+1)-1)*u0*mul//div
            return lab,D
    return lab,0
if __name__=='__main__':
    random.seed(3); P=primes_upto(int(sys.argv[2])); tot={}; bad=0
    cases=[]
    for _ in range(int(sys.argv[1])):
        p,q=sorted(random.sample(P,2)); b=v2((p+1)*(q+1)); cases.append((b+random.randint(1,int(sys.argv[3])),p,q))
    for p in P:                                  # locked pairs and rows killed by q
        for q in P:
            if q>p and (q+1)%p==0:
                b=v2((p+1)*(q+1)); oq=ordm(q)
                for j in (0,1,2):
                    a=(-1-j)%oq
                    while a<=b: a+=oq
                    if a<int(sys.argv[3])+10: cases.append((a,p,q))
                cases.append((b+random.randint(1,int(sys.argv[3])),p,q))
    for a,p,q in cases:
        lab,D=witness(a,p,q)
        if D is None: continue
        if D==0: bad+=1; print('NO CERT',a,p,q); continue
        n=2**a*p*q; m=D-n
        fn={2:a,p:1,q:1}; fm=factor(m)
        if fm is None: tot['(unfactored, skipped)']=tot.get('(unfactored, skipped)',0)+1; continue
        for r,e in fm.items(): fn[r]=fn.get(r,0)+e
        if sigma_mod(fn,D)!=0: bad+=1; print('NOT A WITNESS',lab,a,p,q)
        tot[lab]=tot.get(lab,0)+1
    print('cases',sum(tot.values()),'bad',bad)
    print('  '+', '.join('%s %d'%(k,tot[k]) for k in sorted(tot)))
