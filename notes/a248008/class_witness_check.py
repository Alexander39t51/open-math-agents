import sys, math, itertools
from collections import Counter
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
def okV(E,Vf,Qf):
    V=1; sV=1; Veven=False
    for p,e in Vf:
        if p==2: Veven=True
        V*=p**e; sV*=sig(p,e)
    if math.gcd(V,sV)!=1: return None
    S=[]; M=[]
    for p,e in Qf:
        if sV%p: return None
        if sV%(p**(e+1))==0: S.append((p,e))
        elif e==1: M.append(p)
        else: return None
    Vp=[p for p,e in Vf]
    for x,e in Qf:
        xx=sig(x,2*e)
        for p in Vp+M:
            if p!=x and xx%p==0: return None
    pS=1
    for x,e in S: pS*=x**e
    two=[e for p,e in Qf if p==2]
    a2=two[0] if two else 0
    if not M: return ('sat',V,sV,S,M) if E<=pS else None
    if Veven or sV%2: return None
    mx=max(M); pM=1
    for x in M: pM*=x
    sz1 = (len(M)<=2 and 4*E<=pM*pS) or (E<=pS and 4*E<=mx*pS)
    sz2 = (E<=pS and 2*E<=mx*pS)
    k1 = all(sV%(x**(e+1))==0 for x,e in Qf if x<5) and sV%4==0 and (a2==0 or sV%(2**(a2+3))==0) and sz1
    k2 = (a2==0 or sV%(2**(a2+2))==0) and len(M)%2==1 and sz2 and all(e==1 for p,e in Qf)
    if k1: return ('k1',V,sV,S,M)
    if k2: return ('k2',V,sV,S,M)
    return None
st=Counter()
for n in range(2,N+1):
    m=n; f=[]
    while m>1:
        p=spf[m]; e=0
        while m%p==0: m//=p; e+=1
        f.append((p,e))
    res=None
    for assign in itertools.product((0,1,2),repeat=len(f)):
        Vf=[f[i] for i,a in enumerate(assign) if a==0]
        if not Vf: continue
        Qf=[f[i] for i,a in enumerate(assign) if a==1]
        E=1
        for i,a in enumerate(assign):
            if a==2: E*=f[i][0]**f[i][1]
        res=okV(E,Vf,Qf)
        if res: break
    if not res: continue
    kind,V,sV,S,M=res
    st[kind]+=1
    pS=1
    for x,e in S: pS*=x**e
    good=False
    if kind=='sat':
        D=sigma(pS**2)*sV; cands=[D]
    else:
        cands=[]
        for r in range(len(M)+1):
            for R in itertools.combinations(M,r):
                K=pS
                for x in M:
                    if x not in R: K*=x
                full=sigma(K*K)*sV
                if kind=='k1':
                    cands+= [full//4, full//2, full] + [full*2//y for y in R]
                else:
                    cands+= [full//2, full] + [full*2//y for y in R]
    for D in cands:
        mm=D-n
        if mm>0 and sigma(mm*n)%D==0: good=True; break
    if not good: st['BAD '+kind]+=1; print('BAD',n,f,res)
print(dict(st))
