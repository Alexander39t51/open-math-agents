# sanity check for the density-one argument: for how many n <= N does a smooth split n = K V
# (K = part of n made of primes <= y, for some threshold y) satisfy `saturated_merge`?
import sys, math
N=int(sys.argv[1])
spf=list(range(N+1))
for i in range(2,int(N**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,N+1,i):
            if spf[j]==j: spf[j]=i
def sig(p,e): return (p**(e+1)-1)//(p-1)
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
cnt=0; bad=0
for n in range(2,N+1):
    m=n; f=[]
    while m>1:
        p=spf[m]; e=0
        while m%p==0: m//=p; e+=1
        f.append((p,e))
    ok=False
    for i in range(len(f)):           # K = first i prime powers, V = the rest (non-empty)
        K=1; sK=1; V=1; sV=1
        for p,e in f[:i]: K*=p**e; sK*=sig(p,2*e)
        for p,e in f[i:]: V*=p**e; sV*=sig(p,e)
        D=sK*sV
        if math.gcd(V,D)!=1: continue
        if all(D%(p**(e+1))==0 for p,e in f[:i]):
            ok=True
            if n<=20000:
                mm=D-n
                if not (mm>0 and sigma(mm*n)%D==0): bad+=1
            break
    cnt+=ok
    if n in marks: print(n, cnt, round(100*cnt/(n-1),2))
print('bad',bad)
