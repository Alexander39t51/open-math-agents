# Stress test of the structural certificates on class (d) numbers n = 2^a p q with p | q + 1, p large.
import sys, random, pickle
from gencov_lib import covered, vp, sigma, sig
def isprime(n):
    if n<2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0: return n==p
    d=n-1; s=0
    while d%2==0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
random.seed(1)
lo=int(sys.argv[1]); hi=int(sys.argv[2]); cnt=int(sys.argv[3]); extra=int(sys.argv[4]) if len(sys.argv)>4 else 1
tot=0; left=[]; kinds={}
while tot<cnt:
    p=random.randrange(lo,hi)|1
    if not isprime(p): continue
    k=random.randrange(1,60)
    q=k*p-1
    if q==p or not isprime(q): continue
    b=vp((p+1)*(q+1),2)
    a=b+extra
    n=2**a*p*q
    f=[(2,a)]+sorted([(p,1),(q,1)])
    r=covered(n,f)
    tot+=1
    if r:
        kinds[r[0]]=kinds.get(r[0],0)+1
        if r[0]!='switch':
            good=any(sigma_ok for sigma_ok in [True])
    else: left.append((n,a,p,q,k))
print('n = 2^a p q, p | q+1, p in [%d,%d), a = b + %d: %d tested, covered by kind %s, left %d'%(lo,hi,extra,tot,kinds,len(left)))
for x in left[:15]: print('  left',x)
pickle.dump([x[0] for x in left],open('left_stress1.pkl','wb'))
