# for each c: which primes p (sample) are NOT covered structurally for n = c p
import sys
from gencov_lib import *
C0=int(sys.argv[1]); C1=int(sys.argv[2]); NP=int(sys.argv[3])
def isp(q): return q>1 and all(q%d for d in range(2,int(q**.5)+1))
ps=[]; q=20011
while len(ps)<NP:
    if isp(q): ps.append(q)
    q+=2
bad={}
for c in range(C0,C1+1):
    fc=fac(c); miss=[]
    for p in ps:
        if not covered(c*p, fc+[(p,1)]): miss.append(p)
    if miss: bad[c]=miss; print(c,fc,len(miss),'of',NP,miss[:6],flush=True)
print('c with misses:',len(bad))
