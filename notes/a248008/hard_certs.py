# Reads the lines "a p1 e1 p2 e2 ..." written by classd_fast (class (d) numbers n = 2^a * prod p^e
# without the simplest certificate), runs the pigeonhole master theorems (gencov_lib.general, then
# with boost) and writes "n D1 D2 ..." (candidate values of m + n) for verify_certs2.
# usage: python3 hard_certs.py IN OUT
import sys, time
from collections import Counter
from gencov_lib import general
st=Counter(); t0=time.time(); left=[]
out=open(sys.argv[2],'w')
for line in open(sys.argv[1]):
    z=line.split(); a=int(z[0]); f=[(2,a)]+[(int(z[i]),int(z[i+1])) for i in range(1,len(z),2)]
    n=1
    for p,e in f: n*=p**e
    r=general(n,f)
    if not r:
        r=general(n,f,(1,3,4,6,8,12,24))
        if r: r=('boost '+r[0],)+r[1:]
    if r:
        st[r[0]]+=1; out.write('%d %s\n'%(n,' '.join(str(D) for D in r[2])))
    else:
        left.append(n); out.write('%d\n'%n)
out.close()
print(dict(st),'left',len(left),left[:30],'%.0f s'%(time.time()-t0))
