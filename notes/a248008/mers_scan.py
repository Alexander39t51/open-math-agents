import sys, gmpy2
from gmpy2 import mpz
from sympy import primerange, divisor_sigma, factorint
from collections import defaultdict
B=int(sys.argv[2]) if len(sys.argv)>2 else 300
PMAX=int(sys.argv[1]) if len(sys.argv)>1 else 400
CMAX=int(sys.argv[3]) if len(sys.argv)>3 else 3000
smallp=[int(q) for q in primerange(3,B)]
def v2(x):
    return gmpy2.bit_scan1(mpz(x))
def sig_pp(l,k): return (l**(k+1)-1)//(l-1)
G=[1,3,5,7,9,11,13,15,17,21,31,33,43,51,63,73,85,89,93,127]
res=defaultdict(list)
ps=[p for p in range(5,PMAX,2)]
for p in ps:
    M=(mpz(1)<<p)-1
    for cp in range(1,CMAX,2):
        for g in G:
            if g>1 and gmpy2.gcd(cp,g)!=1: continue
            if cp==g: continue
            eps=v2(abs(cp-g))
            if eps>=p-1 or eps>40: continue
            F=(mpz(1)<<(p+eps))-1
            if F%g: continue
            O=F//g*cp
            X=O-M
            if X<=0: continue
            if v2(X)!=eps: continue
            Xp=X>>eps
            R=[]; w=Xp
            for l in smallp:
                if w%l==0:
                    k=0
                    while w%l==0: w//=l; k+=1
                    R.append((l,k))
            if w%M==0: continue
            # need cp | sigma(R)*tau
            need=cp
            used=[]
            for (l,k) in R:
                s=sig_pp(l,k)
                gg=gmpy2.gcd(need,s)
                if gg>1:
                    need//=gg; used.append((l,k))
                    # repeat gcd for powers
                    gg=gmpy2.gcd(need,s//gg)
            # careful: do exact test instead
            S=1
            for (l,k) in R: S*=sig_pp(l,k)
            tau=3 if w%3==2 else 1
            if (S*tau)%cp: continue
            usedtau = (S%cp!=0)
            # minimal R: those l^k whose sigma shares factor with cp
            key=(cp,g,eps,tuple((l,k) for (l,k) in R if gmpy2.gcd(sig_pp(l,k),cp)>1),usedtau)
            res[key].append(p)
import pickle
pickle.dump(dict(res),open(f"res_{PMAX}_{B}_{CMAX}.pkl","wb"))
print(len(res))
