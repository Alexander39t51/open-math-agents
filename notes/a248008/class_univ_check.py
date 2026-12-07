# universal switch test: squarefree n, primes = 5 mod 6 (chains allowed).
# kernel V (top-down), absorbed primes: M1 (exactly once in sigma(V)), S (square divides).
# X = upper part of M1, R = lower part, |X| = |R|+1 or |R|+2; options D0*h (h=1,2,3), 36*D0/y (y in R), D0 = sK2*sV/6.
import random, sys
from sympy import primerange, factorint, isprime
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
PR=[p for p in primerange(5,3000) if p%6==5]
def sigma(n):
    s=1
    for q,e in factorint(n).items(): s*=(q**(e+1)-1)//(q-1)
    return s
def grow(P,steps):
    P=set(P)
    for _ in range(steps):
        x=random.choice(sorted(P)); 
        # add a prime y with x | y+1 (chain up) or a prime z | x+1 (chain down)
        if random.random()<0.7:
            for c in random.sample(range(6,600,6),40):
                y=c*x-1
                if isprime(y) and y%6==5: P.add(y); break
        else:
            fs=[q for q in factorint(x+1) if q%6==5]
            if fs: P.add(random.choice(fs))
    return sorted(P)
def test(P,E=1):
    n=E
    for p in P: n*=p
    V=[];K=[]
    for p in sorted(P,reverse=True):
        if any((z+1)%p==0 for z in V): K.append(p)
        else: V.append(p)
    sV=1
    for z in V: sV*=z+1
    M1=sorted(x for x in K if sV%(x*x)); S=[x for x in K if sV%(x*x)==0]
    if not K: return 'A',1
    k=len(M1); r=(k-1)//2 if k%2 else (k-2)//2
    if k==0: r=0
    R=M1[:r]; X=M1[r:]
    sK2=1
    for x in K: sK2*=x*x+x+1
    assert (sK2*sV)%6==0
    D0=sK2*sV//6
    opts=[D0*h for h in (1,2,3)]+[36*D0//y for y in R]
    for y in R: assert (36*D0)%y==0
    good=0
    for D in opts:
        if D<=n: return 'SIZE',0
        m=D-n
        okc=all(m%x==0 and m%(x*x)!=0 for x in K) and all(m%z for z in V)
        if D in opts[3:]:
            y=R[opts.index(D)-3]; okc=okc and m%y!=0
        if okc:
            good+=1
            if m*n<10**34: assert sigma(m*n)%D==0,(P,D)
    return ('ok' if good else 'FAIL'), good, len(opts), len(X), len(R), len(S)
from collections import Counter
C=Counter(); nonsw=0; ES=[1,2,3,4,6,7,8,12,16,30,210,2310]; ex=[]
for t in range(int(sys.argv[2]) if len(sys.argv)>2 else 300):
    P=grow(random.sample(PR[:60],random.randint(1,3)),random.randint(2,7))
    if len(P)>9: continue
    for E in ES:
        if any(E%p==0 for p in P): continue
        r=test(P,E)
        C[(E,r[0])]+=1
        if r[0]=='FAIL' and E<=4 and len(ex)<6: ex.append((E,P,r))
for k in sorted(C): print(k,C[k])
for e in ex: print(e)
