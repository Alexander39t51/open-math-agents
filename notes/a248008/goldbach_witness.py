# Goldbach witness: n = K (p + q + 1), p != q primes not dividing n, K | sigma(K n)  =>  m = K p q.
# (general form: n = K s(w), s(w) = sigma(w) - w, gcd(w, n) = 1, K | sigma(K n)  =>  m = K w)
import sys
N=int(sys.argv[1]); CHECK=int(sys.argv[2]) if len(sys.argv)>2 else 20000
spf=list(range(N+1))
for i in range(2,int(N**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,N+1,i):
            if spf[j]==j: spf[j]=i
isp=[False,False]+[spf[i]==i for i in range(2,N+1)]
def fac(n):
    f={}
    while n>1:
        p=spf[n]; f[p]=f.get(p,0)+1; n//=p
    return f
def sigf(f):
    r=1
    for p,e in f.items(): r*=(p**(e+1)-1)//(p-1)
    return r
def sigma_big(x):
    r=1; d=2
    while d*d<=x:
        if x%d==0:
            e=0
            while x%d==0: x//=d; e+=1
            r*=(d**(e+1)-1)//(d-1)
        d+=1 if d==2 else 2
    if x>1: r*=x+1
    return r
def divs(f):
    ds=[1]
    for p,e in f.items(): ds=[d*p**i for d in ds for i in range(e+1)]
    return ds
marks=[10**k for k in range(2,9)]+[3*10**k for k in range(2,9)]
cov=0; covK1=0; noK=0; bad=0; left=[]
odd_cov=0; odd_tot=0
for n in range(2,N+1):
    f=fac(n)
    a=f.get(2,0)
    fo={p:e for p,e in f.items() if p!=2}
    found=None; anyK=False
    for Ko in sorted(divs(fo)):
        K=(1<<a)*Ko
        fk=dict(f)
        for p,e in fac(K).items(): fk[p]=fk[p]+e
        if sigf(fk)%K: continue
        anyK=True
        M=n//K-1
        if M<8: continue
        for p in range(3,M//2):
            if isp[p] and isp[M-p] and n%p and n%(M-p):
                found=(K,p,M-p); break
        if found: break
    if n%2: odd_tot+=1
    if found:
        cov+=1
        if n%2: odd_cov+=1
        if n<=CHECK:
            K,p,q=found; m=K*p*q
            if sigma_big(m*n)%(m+n): bad+=1; print('BAD',n,found)
    else:
        if not anyK: noK+=1
        if len(left)<40 and n>N//2: left.append(n)
    if n in marks:
        print('n<=%d: covered %d (%.2f%%), odd covered %d of %d, no admissible K: %d, bad %d'%(n,cov,100*cov/(n-1),odd_cov,odd_tot,noK,bad))
print('sample of uncovered above N/2:',left)
