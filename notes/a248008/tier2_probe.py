# How much of the hard residue is covered when odd primes may only be unmerged or merged at the
# full exponent (no low merges, no free cofactor, no boost) and 2 is under-merged?
import sys, itertools
import gencov_lib as G
from gencov_lib import sig, vp, clique
def general_r(n,f,GMAX=64):
    roles=[]
    for p,e in f:
        roles.append(list(range(0,e)) if p==2 else [0,e])
    for assign in itertools.product(*roles):
        P=1; mer=[]; unm=[]
        for (p,e),a in zip(f,assign):
            P*=sig(p,e+a)
            if a==0: unm.append(p)
            else: mer.append((p,e,a))
        D0=P; ok=True
        for p in unm:
            while D0%p==0: D0//=p
        for p,e,j in mer:
            v=vp(D0,p)
            if v<min(j,e): ok=False; break
            if j<e: D0//=p**(v-j)
        if not ok or D0<=n: continue
        groups={}
        for d in range(1,GMAX+1):
            if D0%d: continue
            D=D0//d
            if D<=n: break
            good=True; cs=[]
            for p,e,j in mer:
                v=vp(D,p)
                if j<e:
                    if v!=j: good=False; break
                else:
                    if v<e: good=False; break
                    if v==e: cs.append(p)
            if good: groups.setdefault(tuple(cs),[]).append(D)
        if () in groups: return 'plain'
        for cs,Ds in groups.items():
            mods=[(x,x**[ee for pp,ee,jj in mer if pp==x][0]) for x in cs]
            if clique(Ds,mods,len(mods)+1): return 'pigeon'
    return None
tot=0; cov={}
for i,line in enumerate(open(sys.argv[1])):
    if i%int(sys.argv[2]): continue
    z=line.split(); a=int(z[0]); f=[(2,a)]+[(int(z[k]),int(z[k+1])) for k in range(1,len(z),2)]
    n=1
    for p,e in f: n*=p**e
    r=general_r(n,f); tot+=1; cov[r]=cov.get(r,0)+1
print(sys.argv[1],'sampled',tot,cov)
