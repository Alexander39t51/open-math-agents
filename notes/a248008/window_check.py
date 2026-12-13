# Numerical check of the window theorem.  n = 2^a K V, K squarefree odd (merged primes), V odd,
# C = sigma(K^2) sigma(V), b' = v2(C) < a, every x | K divides C, gcd(V, C) = 1.
# For j in a window [j0, j0+w) inside [0, b'] with 2^b' <= 2^(2 j0) K:  D_j = 2^j M_j C / 2^b'.
# Claim: a prime y | V divides M_j for at most one j of the window, a critical x | K (x || C) is bad
# (D_j/x = n/x mod x) for at most two j, provided no prime of K V divides 2^i - 1, 1 <= i < w.
# So if w > omega(V) + 2 #crit, some D_j - n is a witness.  We test the counts and the witnesses.
import random, sys
from math import gcd
def vp(x,p):
    c=0
    while x%p==0: x//=p; c+=1
    return c
def fac(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1 if d==2 else 2
    if n>1: f[n]=f.get(n,0)+1
    return f
def sigma(n):
    s=1
    for p,e in fac(n).items(): s*=(p**(e+1)-1)//(p-1)
    return s
def sig_f(f):
    s=1
    for p,e in f.items(): s*=(p**(e+1)-1)//(p-1)
    return s
def is_wit(m,n,fn):
    # sigma(m n) mod (m+n), factoring m by trial division up to 10^6 then assuming the rest is prime-ish (checked by pow)
    D=m+n; f=dict(fn); x=m; d=2
    while d*d<=x and d<2*10**6:
        while x%d==0: f[d]=f.get(d,0)+1; x//=d
        d+=1 if d==2 else 2
    if x>1:
        if pow(2,x-1,x)!=1 and x>2: return None   # cannot factor: skip
        f[x]=f.get(x,0)+1
    s=1
    for p,e in f.items(): s=s*((pow(p,e+1,D*(p-1))-1)//(p-1))%D
    return s%D==0
random.seed(int(sys.argv[1])); T=int(sys.argv[2]); PM=int(sys.argv[3])
primes=[p for p in range(3,PM) if all(p%d for d in range(2,int(p**.5)+1))]
tested=0; applied=0; maxbadV=0; maxbadX=0; witok=0; witskip=0; fail=0
while tested<T:
    k=random.randint(0,2); u=random.randint(1,3)
    ps=random.sample(primes,k+u); Kp=ps[:k]; Vp=ps[k:]
    K=1
    for x in Kp: K*=x
    Vf={y:random.choice([1,1,1,2,3]) for y in Vp}
    V=1
    for y,e in Vf.items(): V*=y**e
    C=sig_f({x:2 for x in Kp})*sig_f(Vf)
    if any(C%x for x in Kp) or gcd(V,C)>1: continue
    b=vp(C,2)
    if b==0: continue
    tested+=1
    crit=[x for x in Kp if vp(C,x)==1]
    w=len(Vp)+2*len(crit)+1
    j0=b-w+1
    if j0<0 or 2**b>2**(2*j0)*K: continue
    if any((2**i-1)%p==0 for p in Kp+list(Vp) for i in range(1,w)): continue
    for a in random.sample(range(b+1,b+60),6):
        n=2**a*K*V; fn={2:a}; fn.update({x:1 for x in Kp}); fn.update(Vf)
        applied+=1; good=[]
        badV={y:0 for y in Vp}; badX={x:0 for x in crit}
        for j in range(j0,j0+w):
            M=2**(a+j+1)-1; D=2**j*M*(C>>b)
            assert D>n
            ok=True
            for y in Vp:
                if M%y==0: badV[y]+=1; ok=False
            for x in crit:
                if M%x and (D//x-n//x)%x==0: badX[x]+=1; ok=False
            if ok: good.append(D)
        maxbadV=max([maxbadV]+list(badV.values())); maxbadX=max([maxbadX]+list(badX.values()))
        if not good: fail+=1; print('NO GOOD j',a,Kp,Vf); continue
        r=is_wit(good[0]-n,n,fn)
        if r is None: witskip+=1
        elif r: witok+=1
        else: fail+=1; print('NOT A WITNESS',a,Kp,Vf,good[0])
print('decompositions tested',tested,'cases where the theorem applies',applied,'max kills per V-prime',maxbadV,'max bad j per critical prime',maxbadX,'witness confirmed',witok,'unfactored',witskip,'failures',fail)
