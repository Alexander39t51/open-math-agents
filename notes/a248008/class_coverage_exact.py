# n-dependent exponent: one prime l (l^a || n) gets exponent c >= a in m, checked directly on n
# (hval1/hval2 of exact_merge_famb; with NEWMAX > 0 also a new prime l < NEWMAX, a = 0); the other primes are structural (low / saturated / critical
# odd primes by pigeonhole).  Run on the numbers left by class_coverage_general.py.
import sys, math, itertools, pickle
sys.argv=[sys.argv[0],'10']+sys.argv[1:]
GMAX=64; CMAX=int(sys.argv[2]) if len(sys.argv)>2 else 14
NEWMAX=int(sys.argv[4]) if len(sys.argv)>4 else 0
TAUS=(1,3,4,6,8,12,24)
def sig(p,e): return (p**(e+1)-1)//(p-1)
def vp(x,p):
    c=0
    while x%p==0: x//=p; c+=1
    return c
def fac(n):
    f=[]; d=2
    while d*d<=n:
        if n%d==0:
            e=0
            while n%d==0: n//=d; e+=1
            f.append((d,e))
        d+=1
    if n>1: f.append((n,1))
    return f
def sigma(x):
    r=1
    for p,e in fac(x): r*=sig(p,e)
    return r
def clique(Ds, mods, size):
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
def exact(n,f):
    ps=[p for p,e in f]
    new=[(q,0) for q in range(2,NEWMAX+1) if all(q%d for d in range(2,int(q**.5)+1)) and q not in ps]
    for li,(l,a) in enumerate(f+new):
        others=[x for i,x in enumerate(f) if i!=li]
        roles=[['E']+list(range(0,e+1)) for p,e in others]
        for c in range(max(a,1),a+(CMAX if a else 3)+1):
            for assign in itertools.product(*roles):
                E=1; P=sig(l,a+c); mer=[]; unm=[]
                for (p,e),r in zip(others,assign):
                    if r=='E': E*=p**e; continue
                    P*=sig(p,e+r)
                    if r==0: unm.append(p)
                    else: mer.append((p,e,r))
                kk=l**c
                for p,e,j in mer: kk*=p**j
                groups={}
                for tau in TAUS:
                    D0=tau*P; ok=True
                    for p in unm:
                        while D0%p==0: D0//=p
                    for p,e,j in mer:
                        v=vp(D0,p)
                        if v<j: ok=False; break
                        if j<e: D0//=p**(v-j)
                    v=vp(D0,l)
                    if v<a: ok=False
                    elif c>a: D0//=l**(v-a)
                    if not ok or D0<=n: continue
                    for d in range(1,GMAX+1):
                        if D0%d: continue
                        D=D0//d
                        if D<=n: break
                        if vp(D-n,l)!=c: continue          # the n-dependent condition
                        if tau>1:
                            if (tau*P)%D: continue
                            if (D-n)%kk: continue
                            if (E*((D-n)//kk))%tau!=tau-1: continue
                        good=True; cs=[]
                        for p,e,j in mer:
                            v=vp(D,p)
                            if j<e:
                                if v!=j: good=False; break
                            else:
                                if v<e or (v==e and p==2): good=False; break
                                if v==e: cs.append(p)
                        if good: groups.setdefault(tuple(cs),[]).append(D)
                allmer=mer+[(l,a,c)]
                if () in groups: return ('exact',l,c,assign,[groups[()][0]],allmer)
                for cs,Ds in groups.items():
                    mods=[(x,x**[ee for pp,ee,jj in mer if pp==x][0]) for x in cs]
                    q=clique(Ds,mods,len(mods)+1)
                    if q: return ('exact pigeon',l,c,assign,q,allmer)
    return None
left=pickle.load(open(sys.argv[3] if len(sys.argv)>3 else 'left_gen.pkl','rb'))
rest=[]
for n in left:
    f=fac(n); r=exact(n,f)
    if r:
        good=False
        for D in r[4]:
            mm=D-n
            if all(vp(mm,p)==j for p,e,j in r[5]) and sigma(mm*n)%D==0: good=True; break
        print(n,f,r[0],'l',r[1],'c',r[2],'D',r[4][:1],'m',r[4][0]-n,'OK' if good else 'BAD')
    else: rest.append(n)
print('still left',len(rest),rest)
pickle.dump(rest,open('left_exact.pkl','wb'))
