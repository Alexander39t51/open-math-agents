import sys,time,itertools
from math import gcd
from sympy import primerange, n_order, divisors
def lcm(a,b): return a*b//gcd(a,b)
KMAX=3
def setup(ORDMAX,r0,L0,cmax=3*10**5,gmax=4000,dmax=4,pairlim=300):
    global PR,DL,GS,ORDG,CS,schemes
    PR=[l for l in primerange(3,70000) if n_order(2,l)<=ORDMAX]
    DL={}
    for l in PR:
        for j in range(1,KMAX+2):
            mod=l**j
            if mod>3*10**6: break
            o=n_order(2,mod); tab={}; x=1
            for e in range(o):
                tab[x]=e; x=x*2%mod
            DL[(l,j)]=(o,tab)
    GS=set([1])
    for k in range(2,61):
        for d in divisors(2**k-1):
            if d<gmax: GS.add(d)
    GS=sorted(GS); ORDG={g:(n_order(2,g) if g>1 else 1) for g in GS}
    CS={}
    singles=[(l,k) for l in PR for k in range(1,5) if l**k<10**7]
    def addR(R):
        s=1
        for l,k in R: s*=sig(l,k)
        s=odd(s)*3
        for d in divisors(s):
            if 1<d<=cmax: CS.setdefault(d,set()).update(l for l,k in R)
    for R in singles: addR([R])
    small=[(l,k) for (l,k) in singles if l<=pairlim and k<=2]
    for R1,R2 in itertools.combinations(small,2):
        if R1[0]!=R2[0]: addR([R1,R2])
    schemes=[]
    for c,ls in CS.items():
        for g in GS:
            if gcd(c,g)!=1 or c==g: continue
            # template A
            eps=v2(abs(c-g))
            if eps<=62:
                A=(1<<eps)*c-g; B=c-g
                if A>0: trybuild(('A',c,g,eps),A,B,g<<eps,(ORDG[g],(-eps)%ORDG[g]),ls,r0,L0,c)
            for d in range(1,dmax+1):
                A=c-g*4**d; B=(c-g*2**d)<<d
                if A>0: trybuild(('B',c,g,d),A,B,g<<d,(ORDG[g],d%ORDG[g]),ls,r0,L0,c)
    return schemes
def sig(l,k): return (l**(k+1)-1)//(l-1)
def odd(x):
    while x%2==0: x//=2
    return x
def v2(x):
    k=0
    while x%2==0: x//=2; k+=1
    return k
class Scheme:
    __slots__=("lab","c","A","B","scale","chains","const","gcls")
def trybuild(lab,A,B,scale,gcls,ls,r0,L0,c):
    o,res=gcls
    if (r0-res)%gcd(o,L0)!=0: return
    ok=(c==3)
    for l in ls:
        if scale%l==0: continue
        a=A%l; b=B%l
        if a==0 or b==0:
            if a==0 and b==0: ok=True
            continue
        o1,tab=DL[(l,1)]
        t=b*pow(a,-1,l)%l
        if t in tab and (r0-tab[t])%gcd(o1,L0)==0: ok=True; break
    if not ok: return
    s=Scheme(); s.lab=lab; s.c=c; s.A=A; s.B=B; s.scale=scale; s.gcls=gcls; s.chains={}; s.const={}
    for l in PR:
        if scale%l==0: continue
        va=0;a=A
        while a%l==0: a//=l; va+=1
        vb=0;b=B
        if b==0: continue
        while b%l==0: b//=l; vb+=1
        if va!=vb:
            if min(va,vb)>0: s.const[l]=min(va,vb)
            continue
        ch=[]
        for j in range(1,KMAX+2):
            if (l,j) not in DL: break
            o,tab=DL[(l,j)]; mod=l**j
            t=b*pow(a,-1,mod)%mod
            if t in tab: ch.append((o,tab[t]))
            else: break
        if va>0 or ch: s.chains[l]=(va,ch)
    schemes.append(s)
def status(s,l,r,L):
    base,ch=s.chains[l]
    v=base
    for (o,res) in ch:
        d=gcd(o,L)
        if (r-res)%d!=0: return ('def',v)
        if L%o!=0: return ('may',v)
        v+=1
    return ('may',v)
def xmod3(s,r,L):
    if s.scale%3==0: return None
    if 3 in s.chains:
        k,v=status(s,3,r,L)
        if k!='def': return None
    elif 3 in s.const: v=s.const[3]
    else: v=0
    mod=3**(v+1)
    o=n_order(2,mod)
    if L%o!=0: return None
    num=(pow(2,r%o,mod)*s.A-s.B)%mod
    assert num%(3**v)==0
    y=(num//3**v)%3
    return (y*pow(s.scale,-1,3))%3, v
def full(s,r,L):
    o,res=s.gcls
    if L%o!=0 or (r-res)%o!=0: return None
    vals={}
    for l in s.chains:
        k,v=status(s,l,r,L)
        if k=='def' and v>0: vals[l]=v
    for l,v in s.const.items(): vals[l]=v
    c=s.c
    R=[(l,v) for l,v in vals.items() if gcd(sig(l,v),c)>1]
    S=1
    for l,v in R: S*=sig(l,v)
    if S%c==0: return R
    if (3*S)%c!=0: return None
    x3=xmod3(s,r,L)
    if x3 is None: return None
    y,v3=x3
    if v3>0 and not any(l==3 for l,v in R):
        if 3 in vals: R=R+[(3,v3)]
        else: return None
    w=y
    for l,v in R:
        if l!=3 and l%3==2 and v%2==1: w=(w*2)%3
    if w==2: return R+[('tau',3)]
    if w==1:
        for l,v in vals.items():
            if l%3==2 and v%2==1 and (l,v) not in R: return R+[(l,v),('tau',3)]
    return None
def units(r,L,L2):
    return [r+i*L for i in range(L2//L) if gcd(r+i*L,L2)==1]
def uncovered(rs,L):
    return [r for r in rs if not any(full(s,r,L) is not None for s in schemes)]
