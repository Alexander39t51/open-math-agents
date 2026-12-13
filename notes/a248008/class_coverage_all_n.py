"""Coverage of the A248008 theorems of 13 Dec 2026 over all n in [2, N].

covered: class_free_V_pp (ClassPP) or class_free_V_odd (ClassFree2), best split n = E * Q * J * V
exact:   under_merge_g (ClassUnder), n = E * l^a * K * V, D' = sigma(K^2) sigma(V) / d for a
         divisor d <= GMAX, l^b || D' with b < a, D = T' D' where T' is sigma(l^(a+b)) with the
         primes of V removed (GREM = 1) or sigma(l^(a+b)) itself (GREM = 0, under_merge)
Usage: python3 class_coverage_all_n.py N [GMAX] [GREM]
Results, N = 300000:  GMAX 1, GREM 0: 85.7 %;  GMAX 64, GREM 0: 91.6 %;  GMAX 64, GREM 1: 92.1 %
(prime powers 100 %, squarefree 89.8 %, other non-squarefree 93.3 %).
With the valuation c of exact_merge_g computed from n (b = a allowed), GMAX 64, GREM 1, the
certificates cover 99.7 % (846 n left: 14, 18, 42, 70, 117, 124, 180, 196, 297, 372, 450, 720).
"""
import sys, math, itertools
from collections import Counter
N=int(sys.argv[1]); PP=2; GMAX=int(sys.argv[2]) if len(sys.argv)>2 else 1; GREM=int(sys.argv[3]) if len(sys.argv)>3 else 0
spf=list(range(N+1))
for i in range(2,int(N**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,N+1,i):
            if spf[j]==j: spf[j]=i
def sig(p,e): return (p**(e+1)-1)//(p-1)
def okV(E,Vf,Qf):
    V=1; sV=1; Veven=False
    for p,e in Vf:
        if p==2: Veven=True
        V*=p**e; sV*=sig(p,e)
    if math.gcd(V,sV)!=1: return False
    S=[]; M=[]
    for p,e in Qf:
        if sV%p: return False
        if sV%(p**(e+1))==0: S.append((p,e))
        elif e==1: M.append(p)
        else: return False
    Vp=[p for p,e in Vf]
    for x,e in Qf:
        xx=sig(x,2*e)
        for p in Vp+M:
            if p!=x and xx%p==0: return False
    pS=1
    for x,e in S: pS*=x**e
    two=[e for p,e in Qf if p==2]
    a2=two[0] if two else 0
    if not M: return E<=pS
    if Veven or sV%2: return False
    mx=max(M); pM=1
    for x in M: pM*=x
    sz1 = (len(M)<=2 and 4*E<=pM*pS) or (E<=pS and 4*E<=mx*pS)
    sz2 = (E<=pS and 2*E<=mx*pS)
    k1 = all(sV%(x**(e+1))==0 for x,e in Qf if x<5) and sV%4==0 and (a2==0 or sV%(2**(a2+3))==0) and sz1
    k2 = (a2==0 or sV%(2**(a2+2))==0) and len(M)%2==1 and sz2 and (PP!=2 or all(e==1 for p,e in Qf))
    return k1 or k2
def sigma_f(f):
    r=1
    for p,e in f: r*=sig(p,e)
    return r
def exact_ok(n,f):
    # roles: 0 V, 1 K (merged, mn gets p^(2e)), 2 E, 3 the exact prime l (exactly one)
    for li in range(len(f)):
        l,a=f[li]
        rest=f[:li]+f[li+1:]
        for assign in itertools.product((0,1,2),repeat=len(rest)):
            Vf=[rest[i] for i,x in enumerate(assign) if x==0]
            Kf=[rest[i] for i,x in enumerate(assign) if x==1]
            V=1
            for p,e in Vf: V*=p**e
            K=1
            for p,e in Kf: K*=p**e
            sV=sigma_f(Vf); sK=sigma_f([(p,2*e) for p,e in Kf])
            full=sK*sV
            for g in range(1,GMAX+1):
                if full%g: continue
                Dp=full//g
                if Dp%K: continue
                t=Dp; c=0
                while t%l==0: t//=l; c+=1
                if c>=a: continue
                T=sig(l,a+c)
                if GREM:
                    for p,e in Vf:
                        while T%p==0: T//=p
                D=T*Dp
                if n>=D: continue
                if math.gcd(D,V)!=1: continue
                if any(D%(K*p) for p,e in Kf): continue
                return True
    return False
st=Counter(); ex=[]; left=[]
for n in range(2,N+1):
    m=n; f=[]
    while m>1:
        p=spf[m]; e=0
        while m%p==0: m//=p; e+=1
        f.append((p,e))
    sqf=all(e==1 for p,e in f)
    kind='squarefree' if sqf else 'not squarefree'
    if len(f)==1: kind='prime power'
    st[(kind,'total')]+=1
    hit=False
    for assign in itertools.product((0,1,2),repeat=len(f)):
        Vf=[f[i] for i,a in enumerate(assign) if a==0]
        if not Vf: continue
        Qf=[f[i] for i,a in enumerate(assign) if a==1]
        E=1
        for i,a in enumerate(assign):
            if a==2: E*=f[i][0]**f[i][1]
        if okV(E,Vf,Qf): hit=True; break
    if hit: st[(kind,'covered')]+=1
    elif exact_ok(n,f):
        st[(kind,'exact')]+=1
    else: left.append(n)
for k in sorted(st): print(k, st[k], round(100*st[k]/st[(k[0],'total')],1))
tot=sum(v for k,v in st.items() if k[1]=='total'); cov=sum(v for k,v in st.items() if k[1] in('covered','exact'))
print('all n in [2,N]:',tot,'covered incl. exact',cov,round(100*cov/tot,1))
print(len(left),left[:50])
def _two_pk(n):
    while n%2==0: n//=2
    if n==1: return True
    p=spf[n]
    while n%p==0: n//=p
    return n==1
_l2=[n for n in left if not _two_pk(n)]
print('left that are not of the form 2^a p^k (those are done by PPAll up to a thin family):',len(_l2),round(100-100*len(_l2)/(N-1),1),'% covered with them')
print(_l2[:40])
