# Ground truth: every option the evaluator calls 'ok' must be a real witness: D | sigma(m n).
import random, sys
from math import gcd
from pq_mod import setup, opts, v2
def is_prime(n):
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
def rho(n):
    if n%2==0: return 2
    while True:
        c=random.randrange(1,n); x=y=random.randrange(n); d=1
        f=lambda z:(z*z+c)%n
        while d==1:
            x=f(x); y=f(f(y)); d=gcd(abs(x-y),n)
        if d!=n: return d
def factor(n,out=None):
    out={} if out is None else out
    if n==1: return out
    if is_prime(n): out[n]=out.get(n,0)+1; return out
    d=rho(n); factor(d,out); factor(n//d,out); return out
def sigma_mod(f,D):
    s=1
    for p,e in f.items(): s=s*((pow(p,e+1,D*(p-1))-1)//(p-1))%D
    return s
random.seed(11); P=[x for x in range(3,300) if is_prime(x)]
tot=0; bad=0; kinds={}
for _ in range(int(sys.argv[1])):
    p,q=sorted(random.sample(P,2)); b=v2((p+1)*(q+1)); a=b+random.randint(1,int(sys.argv[2]))
    n=2**a*p*q
    for K,f,j,st in opts(a,p,q,first=False):
        if st!='ok': continue
        S=[s for s in setup(p,q) if s[0]==K][0]; u=S[3]*f
        D=2**j*(2**(a+j+1)-1)*u; m=D-n
        fm=factor(m); fn={2:a,p:1,q:1}
        for r,e in fm.items(): fn[r]=fn.get(r,0)+e
        tot+=1; key=(('1' if K==1 else 'p' if K==p else 'q' if K==q else 'pq'),f,'boost' if j>S[2] else 'plain'); kinds[key]=kinds.get(key,0)+1
        if sigma_mod(fn,D)!=0:
            bad+=1
            if bad<5: print('NOT A WITNESS',a,p,q,K,f,j)
print('options checked',tot,'not witnesses',bad)
for k in sorted(kinds): print('  ',k,kinds[k])
