# Rows-with-boost options for class (d) n = 2^a p q.  Every option is an instance of the under-merge
# theorem with residue boost: m + n = D = 2^j M_j u f3, M_j = 2^(a+j+1)-1, K = merged primes,
# u = odd(sigma(K^2) sigma(V)) with the primes of V removed, f3 in {1,3} (3 | sigma(w) if w = 2 mod 3),
# j <= b' + beta, beta = guaranteed v2(sigma(w)) from w mod 8 (5:1, 3:2, 7:3), w = m / (2^j K).
import sys
from math import gcd
def v2(x):
    c=0
    while x%2==0: x//=2; c+=1
    return c
def options(a,p,q,all_rows=False):
    n=2**a*p*q; res=[]
    for K,V in ((1,(p,q)),(p,(q,)),(q,(p,)),(p*q,())):
        C=1
        for x in (p,q):
            C*= (x*x+x+1) if K%x==0 else (x+1)
        bp=v2(C); u0=C>>bp
        for y in V:
            while u0%y==0: u0//=y
        for f3 in (1,3):
            if f3==3 and n%3==0: continue
            u=u0*f3
            for j in range(0,min(a-1,bp+3)+1):
                M=2**(a+j+1)-1; D=2**j*M*u
                if D<=n: continue
                if D%K: continue
                m=D-n; w=m//(2**j*K)
                beta={1:0,5:1,3:2,7:3}[w%8]
                if j>bp+beta: continue
                if f3==3 and w%3!=2: continue
                st='ok'
                if any(M%y==0 for y in V): st='killV'
                else:
                    for x in (p,q):
                        if K%x==0 and D%(x*x) and m%(x*x)==0: st='unlucky'
                res.append((K,j-bp,f3,st,bp))
                if st=='ok' and not all_rows: return res
    return res
def primes_upto(N):
    s=bytearray([1])*(N+1); s[0]=s[1]=0
    for i in range(2,int(N**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(3,N+1) if s[i]]
def run(cases,label):
    tot=0; bad=[]; kinds={}
    for a,p,q in cases:
        tot+=1
        r=options(a,p,q)
        if r and r[-1][3]=='ok':
            K=r[-1][0]; key=('K=1' if K==1 else 'K=p' if K==p else 'K=q' if K==q else 'K=pq', r[-1][1], r[-1][2])
            kinds[key]=kinds.get(key,0)+1
        else: bad.append((a,p,q))
    print(label,'cases',tot,'not covered',len(bad),bad[:30])
    for k in sorted(kinds,key=lambda k:-kinds[k]): print('   ',k,kinds[k])
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='small':
        PM=int(sys.argv[2]); AM=int(sys.argv[3]); P=primes_upto(PM)
        def gen():
            for i,p in enumerate(P):
                for q in P[i+1:]:
                    b=v2((p+1)*(q+1))
                    for a in range(b+1,b+AM+1): yield (a,p,q)
        run(gen(),'small')
    if mode=='lock':
        PM=int(sys.argv[2]); QM=int(sys.argv[3]); AM=int(sys.argv[4]); P=primes_upto(QM)
        def gen():
            for p in P:
                if p>PM: break
                for q in P:
                    if q>p and ((q+1)%p==0 or (p*p+p+1)%q==0 or (q*q+q+1)%p==0):
                        b=v2((p+1)*(q+1))
                        for a in range(b+1,b+AM+1): yield (a,p,q)
        run(gen(),'lock')
    if mode=='mers':
        NM=int(sys.argv[2]); P=primes_upto(300000)
        def pf(N):
            x=2**N-1; r=[]
            for p in P:
                if x%p==0: r.append(p)
            return r
        F={N:pf(N) for N in range(1,NM+4)}
        def gen():
            seen=set()
            for N in range(4,NM+1):
                for dN in (1,2,3):
                    for x in F[N]:
                        for y in F[N-dN]:
                            if x==y: continue
                            p,q=min(x,y),max(x,y); b=v2((p+1)*(q+1))
                            for j1 in range(0,b+4):
                                a=N-1-j1
                                if a>b and (a,p,q) not in seen:
                                    seen.add((a,p,q)); yield (a,p,q)
        run(gen(),'mers')
