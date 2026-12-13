# proportion of n <= N for which some split n = K V satisfies the hypotheses of
#   I : saturated_merge          (K = primes up to a threshold)
#   II: pigeon_two_pow_merge     (any split; critical primes X, options sigma(K^2) sigma(V) / 2^i)
# every case of II below VER is re-checked: one of the r + 1 options is a true witness.
import sys, math, itertools
N=int(sys.argv[1]); VER=int(sys.argv[2]) if len(sys.argv)>2 else 20000
spf=list(range(N+1))
for i in range(2,int(N**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,N+1,i):
            if spf[j]==j: spf[j]=i
def sig(p,e): return (p**(e+1)-1)//(p-1)
def vp(x,p):
    c=0
    while x%p==0: x//=p; c+=1
    return c
def sigma(x):
    r=1; q=2
    while q*q<=x:
        if x%q==0:
            e=0
            while x%q==0: x//=q; e+=1
            r*=sig(q,e)
        q+=1 if q==2 else 2
    if x>1: r*=x+1
    return r
marks=[10**k for k in range(2,8)]+[3*10**k for k in range(2,7)]
c1=c2=bad=0
for n in range(2,N+1):
    m=n; f=[]
    while m>1:
        p=spf[m]; e=0
        while m%p==0: m//=p; e+=1
        f.append((p,e))
    ok1=False
    for i in range(len(f)):
        K=1; sK=1; V=1; sV=1
        for p,e in f[:i]: K*=p**e; sK*=sig(p,2*e)
        for p,e in f[i:]: V*=p**e; sV*=sig(p,e)
        D=sK*sV
        if math.gcd(V,D)==1 and all(D%(p**(e+1))==0 for p,e in f[:i]): ok1=True; break
    ok2=ok1
    if not ok2:
        for mask in range(1<<len(f)):
            K=1; sK=1; V=1; sV=1; Kf=[]
            for i,(p,e) in enumerate(f):
                if mask>>i&1: K*=p**e; sK*=sig(p,2*e); Kf.append((p,e))
                else: V*=p**e; sV*=sig(p,e)
            D=sK*sV
            if V==1 or math.gcd(V,D)!=1 or D%K: continue
            X=[p for p,e in Kf if p!=2 and vp(D,p)==e]
            r=len(X)
            if D%(K*2**(r+1)): continue
            Q=D//(K*2**(r+1))
            if any(x<=2**r for x in X) or V>=2*Q: continue
            ok2=True
            if n<=VER:
                if not any(sigma((D//2**i-n)*n)%(D//2**i)==0 for i in range(r+1)): bad+=1
            break
    c1+=ok1; c2+=ok2
    if n in marks: print(n, round(100*c1/(n-1),2), round(100*c2/(n-1),2), flush=True)
print('bad',bad)
