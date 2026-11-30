import sys
LIM=int(sys.argv[1])
def isp(n):
    if n<2: return False
    if n%2==0: return n==2
    d=3
    while d*d<=n:
        if n%d==0: return False
        d+=2
    return True
# Miller-Rabin + pollard for factoring up to ~1e21
import random, math
def mr(n):
    if n<2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0: return n==p
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def rho(n):
    if n%2==0: return 2
    while True:
        c=random.randrange(1,n); x=y=random.randrange(n); d=1
        while d==1:
            x=(x*x+c)%n; y=(y*y+c)%n; y=(y*y+c)%n
            d=math.gcd(abs(x-y),n)
        if d!=n: return d
def fac(n,f=None):
    if f is None: f={}
    if n==1: return f
    if mr(n): f[n]=f.get(n,0)+1; return f
    for p in (2,3,5,7,11,13):
        if n%p==0:
            while n%p==0: n//=p; f[p]=f.get(p,0)+1
            return fac(n,f)
    d=rho(n); fac(d,f); fac(n//d,f); return f
R1=[];R2=[];R3=[]
for p in range(3,LIM,2):
    if not mr(p): continue
    sp=p*p+p+1
    for x in fac(sp):
        if x<=p: continue
        # R3: q=x | sigma(p^2), r | sigma(q^2), p | r+1
        q=x
        for r in fac(q*q+q+1):
            if r>q and (r+1)%p==0: R3.append((p,q,r))
        # R1 and R2: r=x | sigma(p^2)
        r=x
        for q in fac(r+1):
            if p<q<r and (q*q+q+1)%(p*p)==0: R1.append((p,q,r))
        for q,e in fac(r*r+r+1).items():
            if e>=2 and p<q<r and (q+1)%p==0: R2.append((p,q,r))
print("R1",R1);print("R2",R2);print("R3",R3)
