# class (d): n = 2^a R, R odd, b = v_2(sigma(R)) < a.  Simplest certificate (under_merge_g, K = 1):
# D = T' D', D' = sigma(R) without the primes of R, T' = (2^(a+b+1) - 1) without the primes of R; witness iff D > n.
import sys, math
N=int(sys.argv[1])
spf=list(range(N+1))
for i in range(2,int(N**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,N+1,i):
            if spf[j]==j: spf[j]=i
def fac(n):
    f={}
    while n>1:
        p=spf[n]; f[p]=f.get(p,0)+1; n//=p
    return f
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
tot=0; cov=0; bad=0; left=[]
bya={}
for n in range(2,N+1,2):
    f=fac(n); a=f.pop(2)
    s=1
    for p,e in f.items(): s*=(p**(e+1)-1)//(p-1)
    if s%(2**a)==0: continue
    tot+=1
    R=n>>a
    b=(s&-s).bit_length()-1
    M=2**(a+b+1)-1
    Dp=s; T=M
    for p in f:
        while Dp%p==0: Dp//=p
        while T%p==0: T//=p
    D=T*Dp
    t=bya.setdefault(a,[0,0]); t[0]+=1
    if D>n:
        cov+=1; t[1]+=1
        if n<=20000 and sigma_big((D-n)*n)%D: bad+=1; print('BAD',n)
    else: left.append(n)
print('class (d) up to',N,':',tot,'covered by the simplest under-merge:',cov,'left:',len(left),'bad',bad)
print('by a:',{a:tuple(v) for a,v in sorted(bya.items())})
print('first left:',left[:50])
