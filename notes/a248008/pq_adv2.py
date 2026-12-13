# Adversarial instances for the leaf "p and q both divide the same Mersenne number M_jq"
# (p || q+1, sigma(p^2) prime, q+1 = 2 p r, 3 does not divide r) with the other merged-p row unlucky.
import sys
from math import gcd
from pq_mod import setup, v2
from pq_proof import prove, cert_ok
from pq_adv import is_prime, order
PMAX=int(sys.argv[1]); QMAX=int(sys.argv[2])
tot=0; fails=0; used={}
for p in range(5,PMAX,6):
    if not is_prime(p) or not is_prime(p*p+p+1): continue
    op=order(p)
    if op%2==0: continue
    for kind,r0 in (('alpha',(-pow(4,-1,p))%p),('beta',pow(2,-1,p))):
        r=r0 if r0%2 else r0+p
        while 2*p*r-1<QMAX:
            q=2*p*r-1
            if r%3 and q%8==1 and is_prime(q):
                oq=order(q)
                if oq%2:
                    N=op*oq//gcd(op,oq)
                    for mult in (1,3,5):
                        a=N*mult-1 if kind=='alpha' else N*mult-2
                        b=v2((p+1)*(q+1))
                        if a<=b: continue
                        lab,cand=prove(a,p,q); S=setup(p,q); tot+=1
                        ok=[i for i,c in enumerate(cand) if cert_ok(a,p,q,S,*c)]
                        if not ok: fails+=1; print('FAIL',kind,lab,a,p,q)
                        else: used[(lab,ok[0])]=used.get((lab,ok[0]),0)+1
            r+=2*p
print('instances',tot,'failures',fails)
for k in sorted(used): print('  leaf',k[0],'first valid candidate index',k[1],':',used[k])
