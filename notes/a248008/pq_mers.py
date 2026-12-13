# Targeted hard cases for n = 2^a x y in class (d): x | 2^N - 1, y | 2^(N-1) - 1 with N = a + b + 1
# (both top exponents of 2 are blocked), also x | 2^N - 1 with y | x + 1 or x | y + 1.
import sys
sys.argv=[sys.argv[0],'10','1']
exec(open('pq_scheme.py').read().split("tot=0; fail=[]")[0])
from gencov_lib import covered
def pf(m,lim=300000):
    f=[]; d=3
    while d*d<=m and d<lim:
        if m%d==0:
            f.append(d)
            while m%d==0: m//=d
        d+=2
    if m>1 and m<lim*lim: f.append(m)
    return f
NMAX=int(__import__("os").environ.get("NMAX","64"))
fac={N:pf(2**N-1) for N in range(2,NMAX+2)}
tot=0; fails=[]; fails2=[]; kinds={}
for N in range(6,NMAX+1):
    for x in fac[N]:
        for y in fac[N-1]:
            if x==y: continue
            b=vp((x+1)*(y+1),2); a=N-b-1
            if a<=b: continue
            p,q=min(x,y),max(x,y); tot+=1
            r=scheme(a,p,q)
            if r: kinds[(r[0],len(r[1]))]=kinds.get((r[0],len(r[1])),0)+1
            else:
                fails.append((N,a,b,x,y))
                r2=covered(2**a*p*q,[(2,a),(p,1),(q,1)])
                if not r2: fails2.append((N,a,b,x,y))
                else: kinds[('full:'+r2[0],)]=kinds.get(('full:'+r2[0],),0)+1
print('tested',tot,'kinds',kinds,'restricted scheme fails',len(fails),'full machinery fails',len(fails2))
print(fails[:20]); print(fails2[:20])
