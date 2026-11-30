# rule-based proof plan for odd squarefree n = p q r; checks every rule on all n <= N
import sys, math, collections
N=int(sys.argv[1]); DIRECT=int(sys.argv[2]) if len(sys.argv)>2 else 200000
spf=list(range(N+1))
for i in range(2,int(N**.5)+1):
    if spf[i]==i:
        for j in range(i*i,N+1,i):
            if spf[j]==j: spf[j]=i
def fac(n):
    f={}
    while n>1:
        p=spf[n]; f[p]=f.get(p,0)+1; n//=p
    return f
def facbig(n):
    f={};d=2
    while d*d<=n:
        while n%d==0: n//=d; f[d]=f.get(d,0)+1
        d+=1 if d==2 else 2
    if n>1: f[n]=f.get(n,0)+1
    return f
def sig(n):
    s=1
    for p,e in facbig(n).items(): s*=(p**(e+1)-1)//(p-1)
    return s
def vp(x,p):
    c=0
    while x%p==0: x//=p;c+=1
    return c
s2=lambda x:x*x+x+1
def cand(n,E,K,V,D):
    """shape check; returns True iff valid witness by merge_KE_core (K-primes do not divide w)"""
    Kp=math.prod(K); Vp=math.prod(V); Ep=math.prod(E)
    S=math.prod(s2(x) for x in K)*math.prod(y+1 for y in V)
    assert Ep*Kp*Vp==n and D>n, ("size",n,E,K,V,D)
    assert S%D==0 and D%Kp==0 and math.gcd(D,Vp)==1, ("shape",n,E,K,V,D)
    w=(D-n)//Kp
    return math.gcd(w,Kp)==1
def rule(p,q,r):
    n=p*q*r
    a=(q+1)%p==0; b=(r+1)%p==0; c=(r+1)%q==0
    if not(a or b or c):
        return "A",[cand(n,[],[],[],0) if False else (math.gcd(n,(p+1)*(q+1)*(r+1))==1)]
    if a and b and not c:
        return "E",[cand(n,[],[p],[q,r],s2(p)*(q+1)*(r+1))]
    if a and c and not b:
        D=s2(q)*(p+1)*(r+1); return "F",[cand(n,[],[q],[p,r],D//h) for h in (1,2)]
    if b and c:
        B=lambda: cand(n,[p],[q],[r],s2(q)*(r+1))
        if (r+1)%(q*q)==0: return "G0",[B()]
        if s2(q)%p==0 or (r+1)%(p*p)==0:
            return "G1",[cand(n,[],[p,q],[r],s2(p)*s2(q)*(r+1)),B()]
        return "G2",[B(),cand(n,[],[q],[p,r],s2(q)*(p+1)*(r+1)//p)]
    if c:
        if s2(q)%p: 
            D=s2(q)*(p+1)*(r+1); return "B1",[cand(n,[],[q],[p,r],D//h) for h in (1,2)]
        Z=lambda: cand(n,[p],[q],[r],s2(q)*(r+1))
        if vp(s2(q),p)==1: return "B2a",[Z(),cand(n,[],[q],[p,r],s2(q)//p*(p+1)*(r+1))]
        if s2(p)%r: return "B2b",[Z(),cand(n,[],[p,q],[r],s2(p)*s2(q)*(r+1))]
        return "R1",[]
    if a:
        if s2(p)%r:
            D=s2(p)*(q+1)*(r+1); return "C1",[cand(n,[],[p],[q,r],D//h) for h in (1,2)]
        v=vp(s2(r),q)
        if v>=2: return "R2",[]
        D=s2(p)*s2(r)*(q+1)//q**v
        return "C2",[cand(n,[],[p,r],[q],D//h) for h in ((1,2,3) if p!=3 else (1,2))]
    # b only
    if s2(p)%q:
        D=s2(p)*(q+1)*(r+1); return "D1",[cand(n,[],[p],[q,r],D//h) for h in (1,2)]
    if s2(q)%r==0: return "R3",[]
    D=s2(p)*s2(q)*(r+1)
    return "D2",[cand(n,[],[p,q],[r],D//h) for h in ((1,2,3) if p!=3 else (1,2))]
st=collections.Counter(); bad=[]
for n in range(105,N+1,2):
    f=fac(n)
    if len(f)!=3 or any(e>1 for e in f.values()): continue
    p,q,r=sorted(f)
    try:
        name,res=rule(p,q,r)
    except AssertionError as e:
        bad.append(("ASSERT",p,q,r,str(e)[:80])); continue
    st[name]+=1
    if not any(res): bad.append((name,p,q,r))
print(dict(st)); print("bad:",len(bad),bad[:20])
