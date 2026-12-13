# Adversarial instances for the rare leaves of the case tree (p | q+1 exactly once, sigma(p^2) prime,
# q+1 = 2 p r): the merged-p rows are all dead by construction, so the proof must fall back on
# merging q at the killed row.  (alpha7): a even, q | 2^(a+1)-1, 2^(a+1) = 5/22, r = 5/48 (mod p).
# (beta7): a odd, q | 2^(a+2)-1, 2^(a+1) = 23/191, r = -A/(2(A-1)) (mod p).
import sys
from math import gcd
from pq_mod import setup, v2
from pq_proof import prove, cert_ok, check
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
def factor_small(n):
    f=[]; d=2
    while d*d<=n:
        if n%d==0:
            f.append(d)
            while n%d==0: n//=d
        d+=1
    if n>1: f.append(n)
    return f
def order(q):
    o=q-1
    for l in factor_small(q-1):
        while o%l==0 and pow(2,o//l,q)==1: o//=l
    return o
def crt(a1,m1,a2,m2):
    g=gcd(m1,m2)
    if (a1-a2)%g: return None
    l=m1//g*m2
    # solve a = a1 + m1 t = a2 mod m2
    t=((a2-a1)//g*pow(m1//g,-1,m2//g))%(m2//g)
    return (a1+m1*t)%l, l
if __name__!='__main__': PMAX=QMAX=0
else: PMAX=int(sys.argv[1]); QMAX=int(sys.argv[2])
found={'alpha7':0,'beta7':0}; used={}; fails=0; deep=0
for p in range(5,PMAX,6):                       # p = 5 mod 6
    if not is_prime(p) or not is_prime(p*p+p+1): continue
    op=order(p)
    for kind in ('alpha7','beta7'):
        if kind=='alpha7':
            if p==11: continue
            A=5*pow(22,-1,p)%p; r0=5*pow(48,-1,p)%p; jq=0
        else:
            if p==191: continue
            A=23*pow(191,-1,p)%p
            if (A-1)%p==0: continue
            r0=(-A*pow(2*(A-1),-1,p))%p; jq=1
        if A==0 or r0==0: continue
        als=[al for al in range(op) if pow(2,al+1,p)==A]
        if not als: continue
        al=als[0]
        r=r0 if r0%2 else r0+p
        while 2*p*r-1<QMAX:
            q=2*p*r-1
            if r%3 and q%8==1 and (p*p+p+1)*r%8==7 and is_prime(q):
                oq=order(q)
                # a = al mod op, a = -1-jq mod oq, a parity fixed (even for alpha, odd for beta)
                s1=crt(al,op,(-1-jq)%oq,oq)
                if s1:
                    s2=crt(s1[0],s1[1],0 if kind=='alpha7' else 1,2)
                    if s2:
                        a0,L=s2
                        b=v2((p+1)*(q+1))
                        for a in (a0+k*L for k in range(0,4)):
                            if a<=b+3: continue
                            lab,cand=prove(a,p,q); S=setup(p,q)
                            found[kind]+=1
                            ok=[i for i,c in enumerate(cand) if cert_ok(a,p,q,S,*c)]
                            if not ok: fails+=1; print('FAIL',kind,lab,a,p,q)
                            else:
                                K=cand[ok[0]][0]; key=(lab,'K=p' if K==p else 'K=q')
                                used[key]=used.get(key,0)+1
                                if K==q: deep+=1
                            if lab!='B.e1.q': print('label mismatch',kind,lab,a,p,q)
            r+=2*p
if __name__=='__main__':
    print('instances',found,'failures',fails,'needed the merged-q pair',deep)
    for k in sorted(used): print('  ',k,used[k])
