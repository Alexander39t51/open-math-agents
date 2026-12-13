# Modular evaluator of the row options for n = 2^a p q (class (d)): no big integers in a.
# Option = (K, f, j): m + n = D = 2^j M_j u f, u = odd(sigma(K^2) sigma(V)) with V-primes removed.
import sys
from math import gcd
def v2(x):
    c=0
    while x%2==0: x//=2; c+=1
    return c
BETA={1:0,5:1,3:2,7:3}
def setup(p,q):
    S=[]
    for K,V in ((1,(p,q)),(p,(q,)),(q,(p,)),(p*q,())):
        C=1
        for x in (p,q): C*=(x*x+x+1) if K%x==0 else (x+1)
        bp=v2(C); u0=C>>bp
        for y in V:
            while u0%y==0: u0//=y
        S.append((K,V,bp,u0))
    return S
def row(a,p,q,K,V,bp,u,j):
    """status of option D = 2^j M_j u (u already includes f).  returns None if structurally invalid,
       else 'ok' / 'killV' / 'unlucky'"""
    if j>a-1: return None
    pq=p*q
    # size: 2^j (2^(a+j+1)-1) u > 2^a pq  <=>  X*2^(a-j) > u, X = 2^(2j+1) u - pq
    X=(u<<(2*j+1))-pq
    if X<=0: return None
    if a-j<=u.bit_length() and (X<<(a-j))<=u: return None
    Mod=(1<<j)*K*K*24*pq
    Mj=(pow(2,a+j+1,Mod)-1)%Mod
    D=(1<<j)*Mj*u%Mod
    n=pow(2,a,Mod)*pq%Mod
    m=(D-n)%Mod
    if m%((1<<j)*K): return None          # K must divide D (2^j always does)
    w=m//((1<<j)*K)                       # known mod 24*K*pq/gcd..., enough for mod 8, 3, K-primes
    if j>bp+BETA[w%8]: return None
    if u%3==0 and (u//3)%3!=0 and False: pass
    for y in V:
        if Mj%y==0: return 'killV'
    for x in (p,q):
        if K%x==0 and D%(x*x)!=0 and w%x==0: return 'unlucky'
    return 'ok'
def opts(a,p,q,S=None,Ks=None,first=True):
    S=S or setup(p,q); n3=(p%3==0 or q%3==0); out=[]
    for K,V,bp,u0 in S:
        if Ks is not None and K not in Ks: continue
        for f in (1,3):
            if f==3 and n3: continue
            u=u0*f
            for j in range(0,min(a-1,bp+3)+1):
                if f==3:
                    # need 3 | sigma(w): w = 2 mod 3; w = M_j u/K - 2^(a-j) pq/K = -2^(a-j) pq/K mod 3
                    if (pow(2,a-j,3)*(p*q//K))%3!=1: continue
                st=row(a,p,q,K,V,bp,u,j)
                if st is None: continue
                out.append((K,f,j,st))
                if first and st=='ok': return out
    return out
if __name__=='__main__':
    # cross-check against the big-integer version
    from pq_tree import options
    import random
    random.seed(5); bad=0; tot=0
    P=[x for x in range(3,400) if all(x%d for d in range(2,int(x**.5)+1))]
    for _ in range(4000):
        p,q=sorted(random.sample(P,2)); b=v2((p+1)*(q+1)); a=b+random.randint(1,80)
        A=sorted((K,f,j,st) for K,dj,f,st,bp in [(K,dj,f3,st,bp) for K,dj,f3,st,bp in options(a,p,q,all_rows=True)] for j in [dj+bp])
        B=sorted(opts(a,p,q,first=False))
        tot+=1
        if A!=B:
            bad+=1
            if bad<4: print('MISMATCH',a,p,q,'\n big',A,'\n mod',B)
    print('cross-check',tot,'mismatches',bad)
