"""Structural coverage of the A248008 theorems over all n in [2, N] (13 Dec 2026, second version).

Step 1 (switching theorems): class_free_V_pp (ClassPP), class_free_V_odd (ClassFree2).
Step 2 (pigeonhole master theorems, ClassMulti: unified_fam, exact_merge_fam, two_crit_fam):
  every prime power p^e || n gets a role: E (free), or a target exponent j of p in m:
    j = 0 (unmerged), 0 < j < e (low), j = e (saturated, or critical if p^e || D),
    j = e + 1 for p = 2 only (critical power of two; sigma(2^(2e+1)) enters D).
  P = prod sigma(p^(e+j)); D0 = P without the primes of role 0 and with low primes cut to p^j.
  Options D = D0 / d for d <= GMAX.  Success if some option has no critical prime, or if a
  family of options with the same critical set X has |X| + 1 members that are pairwise
  incongruent modulo every odd x in X (and, when 2 is critical, such a family inside each
  class D / 2^e = 1, 3 mod 4).
Step 3 (BOOST = 1, ClassBoost: unified_famb, exact_merge_famb, two_crit_famb): options
  D = tau * D0 / d with tau in {3, 4, 6, 8, 12, 24}, allowed when E w = -1 mod tau for the
  cofactor w of m (a residue condition on n; the pairing lemma gives tau | sigma(E w)).
Usage: python3 class_coverage_general.py N [GMAX] [VERIFY_UP_TO] [BOOST]
Results, GMAX 64: N = 300000 without boost 99.2 % (2400 left); with boost 24 left
(1016, 5080, 13208, 37592, ...: mostly 1016 q; all 87658 master-theorem cases re-verified as
true witnesses).  N = 1000000 with boost: 69 left.
"""
import sys, math, itertools
from collections import Counter
N=int(sys.argv[1]); GMAX=int(sys.argv[2]) if len(sys.argv)>2 else 64
VER=int(sys.argv[3]) if len(sys.argv)>3 else 0
BOOST=int(sys.argv[4]) if len(sys.argv)>4 else 0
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
    k2 = (a2==0 or sV%(2**(a2+2))==0) and len(M)%2==1 and sz2 and all(e==1 for p,e in Qf)
    return k1 or k2
def clique(Ds, mods, size):
    """find `size` members of Ds pairwise incongruent for every (x, x^e) in mods"""
    if size<=1: return Ds[:1] if Ds else None
    keys=[tuple((D//q)%x for x,q in mods) for D in Ds]
    def ok(i,j): return all(a!=b for a,b in zip(keys[i],keys[j]))
    def ext(sel,start):
        if len(sel)==size: return sel
        for i in range(start,len(Ds)):
            if all(ok(i,j) for j in sel):
                r=ext(sel+[i],i+1)
                if r: return r
        return None
    r=ext([],0)
    return [Ds[i] for i in r] if r else None
def general(n,f,taus=(1,)):
    roles=[]
    for p,e in f:
        r=['E']+list(range(0,e+1))
        if p==2: r.append(e+1)
        roles.append(r)
    for assign in itertools.product(*roles):
        E=1; P=1; mer=[]; unm=[]
        for (p,e),a in zip(f,assign):
            if a=='E': E*=p**e; continue
            P*=sig(p,e+a)
            if a==0: unm.append(p)
            else: mer.append((p,e,a))
        if not unm and not mer: continue
        groups={}
        kk=1
        for p,e,j in mer: kk*=p**j
        for tau in taus:
          D0=tau*P; ok=True
          for p in unm:
            while D0%p==0: D0//=p
          for p,e,j in mer:
            v=vp(D0,p)
            if v<min(j,e): ok=False; break
            if j<e: D0//=p**(v-j)
            elif j>e: D0//=p**(v-e)
          if not ok or D0<=n: continue
          for d in range(1,GMAX+1):
            if D0%d: continue
            D=D0//d
            if D<=n: break
            if tau>1:
                # boost: E w = -1 mod tau for the cofactor w of m = (prod p^j) w
                if (tau*P)%D: continue
                if (D-n)%kk: continue
                if (E*((D-n)//kk))%tau!=tau-1: continue
            good=True; cs=[]
            for p,e,j in mer:
                v=vp(D,p)
                if j<e:
                    if v!=j: good=False; break
                elif j==e:
                    if v<e or (v==e and p==2): good=False; break
                    if v==e: cs.append(p)
                else:
                    if v!=e: good=False; break
                    cs.append(2)
            if good: groups.setdefault(tuple(cs),[]).append(D)
        if () in groups: return ('plain',assign,[groups[()][0]],mer)
        for cs,Ds in groups.items():
            mods=[(x,x**[ee for pp,ee,jj in mer if pp==x][0]) for x in cs if x!=2]
            if 2 in cs:
                e2=[ee for pp,ee,jj in mer if pp==2][0]
                A=[D for D in Ds if (D>>e2)%4==1]; B=[D for D in Ds if (D>>e2)%4==3]
                ca=clique(A,mods,len(mods)+1); cb=clique(B,mods,len(mods)+1) if ca else None
                if ca and cb: return ('two',assign,ca+cb,mer)
            else:
                c=clique(Ds,mods,len(mods)+1)
                if c: return ('pigeon',assign,c,mer)
    return None
st=Counter(); left=[]
for n in range(2,N+1):
    m=n; f=[]
    while m>1:
        p=spf[m]; e=0
        while m%p==0: m//=p; e+=1
        f.append((p,e))
    kind='prime power' if len(f)==1 else ('squarefree' if all(e==1 for p,e in f) else 'not squarefree')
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
    if hit: st[(kind,'switch')]+=1; continue
    r=general(n,f)
    if not r and BOOST:
        r=general(n,f,(1,3,4,6,8,12,24))
        if r: r=('boost '+r[0],)+r[1:]
    if r:
        st[(kind,r[0])]+=1
        if n<=VER:
            good=False
            for D in r[2]:
                mm=D-n
                if all(vp(mm,p)==j for p,e,j in r[3]) and sigma(mm*n)%D==0: good=True; break
            st['verified' if good else 'BAD']+=1
            if not good: print('BAD',n,f,r)
    else: left.append(n)
for k in sorted(st,key=str): print(k, st[k])
tot=N-1
print('all n in [2,N]:',tot,'covered',tot-len(left),round(100*(tot-len(left))/tot,2),'left',len(left))
print(left[:80])
import pickle; pickle.dump(left,open('left_gen.pkl','wb'))
