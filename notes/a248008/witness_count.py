import sys
M=int(sys.argv[1]); ns=[int(a) for a in sys.argv[2:]]
# sigma sieve up to M
sg=[0]*(M+1)
for d in range(1,M+1):
    for k in range(d,M+1,d): sg[k]+=d
spf=list(range(M+1))
for i in range(2,int(M**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,M+1,i):
            if spf[j]==j: spf[j]=i
def fac(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
def sig(p,e): return (p**(e+1)-1)//(p-1)
for n in ns:
    fn=fac(n); wit=[]
    for m in range(1,M+1):
        # sigma(m n) = sigma(m') * prod over p | n of sigma(p^(e+v)) where m = m' * prod p^v
        mm=m; s=1
        for p,e in fn.items():
            v=0
            while mm%p==0: mm//=p; v+=1
            s*=sig(p,e+v)
        if (s*sg[mm])%(m+n)==0: wit.append(m)
    cnt=[sum(1 for w in wit if w<=10**k) for k in range(1,8) if 10**k<=M]
    print(n,'witnesses up to 10^k:',cnt,'first',wit[:8])
