# n = 2 * prod P, P primes = 5 mod 6: universal switch with 2 as free cofactor (E) or as merged prime (in K).
import random, sys
from sympy import primerange, factorint, isprime
from collections import Counter
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
PR=[p for p in primerange(5,3000) if p%6==5]
def sigma(n):
    s=1
    for q,e in factorint(n).items(): s*=(q**(e+1)-1)//(q-1)
    return s
def grow(P,steps):
    P=set(P)
    for _ in range(steps):
        x=random.choice(sorted(P))
        if random.random()<0.7:
            for c in random.sample(range(6,600,6),40):
                y=c*x-1
                if isprime(y) and y%6==5: P.add(y); break
        else:
            fs=[q for q in factorint(x+1) if q%6==5]
            if fs: P.add(random.choice(fs))
    return sorted(P)
def test(P,mode):
    n=2
    for p in P: n*=p
    V=[];K=[]
    for p in sorted(P,reverse=True):
        if any((z+1)%p==0 for z in V): K.append(p)
        else: V.append(p)
    sV=1
    for z in V: sV*=z+1
    M1=sorted(x for x in K if sV%(x*x))
    k=len(M1); r=0 if k==0 else ((k-1)//2 if k%2 else (k-2)//2)
    R=M1[:r]
    KK=K+([2] if mode=='merge' else [])
    if not KK: return 'noK'
    sK2=1
    for x in KK: sK2*=x*x+x+1
    D0=sK2*sV//6
    opts=[(D0*h,None) for h in (1,2,3,6)]+[(36*D0//y,y) for y in R]
    good=0; size=0
    for D,y in opts:
        if D<=n: size+=1; continue
        m=D-n
        okc=all(m%x==0 and m%(x*x)!=0 for x in KK) and all(m%z for z in V)
        if y: okc=okc and m%y!=0
        if okc:
            good+=1
            if m*n<10**34: assert sigma(m*n)%D==0,(P,D)
    return 'ok' if good else ('SIZE' if size else 'FAIL')
C=Counter(); ex=[]; L=Counter()
for t in range(int(sys.argv[2])):
    P=grow(random.sample(PR[:60],random.randint(1,3)),random.randint(0,7))
    if len(P)>9: continue
    a=test(P,'E'); b=test(P,'merge')
    C[(a,b)]+=1
    if a!='ok' and b!='ok': L[len(P)]+=1
    if a!='ok' and b!='ok' and len(P)>1 and len(ex)<12: ex.append((P,a,b))
for k in sorted(C): print(k,C[k])
for e in ex: print(e)
print('uncovered by |P|:',dict(L))
