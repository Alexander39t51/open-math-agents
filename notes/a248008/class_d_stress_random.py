# Random class (d) numbers n = 2^a R: R = product of r prime powers, primes from a pool that forces
# many interlocks (small primes), a = v_2(sigma(R)) + extra.  Coverage by the structural certificates.
import sys, random, pickle, time
from gencov_lib import covered, vp, sig
random.seed(int(sys.argv[5]) if len(sys.argv)>5 else 7)
PMAX=int(sys.argv[1]); r=int(sys.argv[2]); cnt=int(sys.argv[3]); EMAX=int(sys.argv[4])
pr=[p for p in range(3,PMAX) if all(p%d for d in range(2,int(p**.5)+1))]
tot=0; left=[]; kinds={}; t0=time.time()
while tot<cnt:
    ps=sorted(random.sample(pr,r))
    f=[(p,random.choice([1]*3+list(range(1,EMAX+1)))) for p in ps]
    sR=1; R=1
    for p,e in f: sR*=sig(p,e); R*=p**e
    b=vp(sR,2); a=b+random.randrange(1,4)
    n=2**a*R
    ff=[(2,a)]+f
    res=covered(n,ff); tot+=1
    if res: kinds[res[0]]=kinds.get(res[0],0)+1
    else: left.append((n,ff))
print('primes < %d, %d odd prime powers, exponents <= %d: %d tested, %s, left %d (%.0f s)'%(PMAX,r,EMAX,tot,kinds,len(left),time.time()-t0))
for x in left[:12]: print('  left',x)
pickle.dump([x[0] for x in left],open('left_stress2_%d_%d.pkl'%(PMAX,r),'wb'))
