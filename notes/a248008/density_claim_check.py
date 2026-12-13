# brute-force test of the Claim of DENSITY_ONE.md Part II (and Part I with R = 0 logic):
# for every n <= N and every (y, z) on a grid: if (B1), (B3)-(B7) hold with R = floor(log2 y),
# then one of sigma(K^2) sigma(V) / 2^i - n (i <= r) must be a witness.
import sys, math
N=int(sys.argv[1])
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
grid=[(y,z) for y in (2,3,4,5,7,8,11,16,20) for z in (y,y+1,y+3,2*y,3*y,y*y,50,200)]
hits=0; bad=0; rdist={}
for n in range(2,N+1):
    m=n; f=[]
    while m>1:
        p=spf[m]; e=0
        while m%p==0: m//=p; e+=1
        f.append((p,e))
    for y,z in grid:
        R=int(math.log2(y))
        if any(p>y and e>1 for p,e in f): continue                      # B1
        big=[p for p,e in f if p>z]; T=[p for p,e in f if y<p<=z]; small=[(p,e) for p,e in f if p<=y]
        if len(T)>R: continue                                            # B3
        ok=True
        for p,e in small+([(2,0)] if n%2 else []):                       # B4
            if sum(1 for q in big if (q+1)%p==0) < e+R+1: ok=False; break
        if not ok: continue
        if any((q2+1)%q==0 for q in big for q2,_ in f): continue        # B5
        if any(p<=z and q>y and q!=p and sig(p,2*e)%q==0 for p,e in f for q,_ in f): continue  # B6
        if any((u2+1)%u==0 for u in T for u2 in T): continue            # B7
        V0=1
        for q in big: V0*=q
        sV0=sigma(V0)
        U=[u for u in T if sV0%u]
        V=V0
        for u in U: V*=u
        K=n//V
        D0=sigma(K*K)*sigma(V)
        X=[x for x in T if x not in U and D0%(x*x)]
        r=len(X)
        hits+=1; rdist[r]=rdist.get(r,0)+1
        good = D0%(K*2**(r+1))==0 and math.gcd(D0,V)==1 and any(sigma((D0//2**i-n)*n)%(D0//2**i)==0 for i in range(r+1))
        if not good:
            bad+=1
            if bad<10: print('BAD',n,f,y,z,K,V,X)
print('cases',hits,'bad',bad,'r distribution',rdist)
