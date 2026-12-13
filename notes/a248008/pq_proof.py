# The decision procedure of the paper proof for class (d) n = 2^a p q (p < q odd primes,
# a > b = v2((p+1)(q+1))).  prove(a,p,q) returns the leaf of the case tree and the short list of
# candidate certificates of which the proof says at least one is valid.  check() tests that claim
# with the independent evaluator pq_mod.row (which was itself compared with real witnesses).
# Candidate = (K, j, mul, div): m + n = 2^j (2^(a+j+1)-1) u0 mul / div, u0 = odd(sigma(K^2) sigma(V))
# with the primes of V removed; mul = 3 means "3 | sigma(w) because w = 2 mod 3".
import sys
from math import gcd
from pq_mod import setup, row, v2
EXC={(5,3,73),(6,3,73),(6,11,73)}
def odd(x):
    while x%2==0: x//=2
    return x
def lpf(x):
    d=3
    while d*d<=x:
        if x%d==0: return d
        d+=2
    return x
def kills(a,j,y): return pow(2,a+j+1,y)==1
def prove(a,p,q):
    b=v2((p+1)*(q+1)); ep=v2(p+1); e=v2(q+1)
    if (q+1)%p:                                           # ---- Case A: p does not divide q+1
        Cp=odd((p+1)*(q+1))
        if b>=4:
            if p>=5: return ('A1',[(1,j,1,1) for j in (b,b-1,b-2)])
            return ('A1.p3',[(1,j,1,1) for j in ((b,b-1,b-2,b-3) if b>=5 else (b,b-1,b-2))])
        dead=[j for j in (b,b-1) if kills(a,j,p) or kills(a,j,q)]
        if len(dead)<2: return ('A2.plain',[(1,b,1,1),(1,b-1,1,1)])
        if a<=b+3: return ('A2.small',None) if (a,p,q) in EXC else ('A2.small?',[])
        y=p if kills(a,b-1,p) else q
        if y==3: return ('A2.S1',[(1,1,1,1)])
        if Cp%8!=7: return ('A2.boost',[(1,b+1,1,1)])
        if p!=3:
            j=b-2 if (pow(2,a-(b-2),3)*p*q)%3==1 else b+1
            return ('A2.T',[(1,j,3,1)])
        return ('A2.S2?',[])                              # cannot happen (see the proof)
    # ---- Case B: p | q+1
    s=0; r=(q+1)>>e
    while r%p==0: r//=p; s+=1
    P=p*p+p+1
    if s>=2: return ('B.sat',[(p,e,1,1),(p,e-1,1,1)])
    if p==3:
        if e>=3:
            if r%3==1: return ('B3.r1',[(3,e,1,1),(3,e-1,1,1)])
            j1=e if (e-a-1)%2==0 else e-1
            return ('B3.r2',[(3,j1,1,1),(3,j1-2,1,1)])
        if r%3==1: return ('B3.r1',[(3,e,1,1),(3,e-1,1,1)])
        jB=[j for j in range(0,e+1) if (j-a-1)%2==0]
        if e==2 and len(jB)==2: return ('B3.e2odd',[(3,0,1,1),(3,2,1,1)])
        jA=[j for j in ((2,3) if e==1 else (3,4)) if (j-a)%2==0]
        return ('B3.mix',[(3,jB[0],1,1),(1,jA[0],1,1)])
    if lpf(P)<P:
        d=lpf(P); return ('B.Pcomp',[(p,j,1,dd) for j in (e,e-1) for dd in (1,d)])
    if r%3==0: return ('B.3r',[(p,j,1,dd) for j in (e,e-1) for dd in (1,3)])
    # P prime, 3 does not divide r: p = 2 mod 3, q = 1 mod 3
    par=[j for j in range(max(0,e-3),e+1) if (a-j)%2==0]
    if e>=3: return ('B.e3',[(p,j,mul,1) for j in par[-2:] for mul in (1,3)])
    rho=P*r%8
    if e==2:
        if a%2==0: return ('B.e2even',[(p,j,mul,1) for j in (0,2) for mul in (1,3)])
        if not kills(a,1,q): return ('B.e2odd',[(p,1,1,1),(p,1,3,1)])
        return ('B.gamma?',[])                            # cannot happen: q | 2^(a+2)-1, a odd, forces q = +-1 mod 8
    jr=a%2                                                # e = 1: the row whose parity allows the factor 3
    if not kills(a,jr,q): return ('B.e1',[(p,jr,1,1),(p,jr,3,1)])
    # the row jr is killed by q; the other row 1-jr is not
    cand=[(p,1-jr,1,1)]
    if not kills(a,jr,p):                                 # merge q at the killed row, two divisors
        return ('B.e1.q',cand+[(q,jr,1,1),(q,jr,1,odd(p+1))])
    if rho not in (3,7): return ('B.e1.pq?',[])           # cannot happen: q = 1 mod 8 forces rho in {3,7}
    if jr==0: cand+=[(p,2,1,1)] if rho==3 else [(p,2,3,1)]                # (alpha), p | M_0
    else: cand+=[(p,2,1,1)] if rho==3 else [(p,3,3,1)]                    # (beta),  p | M_1
    return ('B.e1.pq%d'%rho,cand)
def cert_ok(a,p,q,S,K,j,mul,div):
    if j<0: return False
    for (K2,V,bp,u0) in S:
        if K2!=K: continue
        if u0%div: return False
        if mul==3:
            if (p*q)%3==0 or (pow(2,a-j,3)*(p*q//K))%3!=1: return False
        return row(a,p,q,K,V,bp,u0*mul//div,j)=='ok'
    return False
def check(a,p,q,S=None):
    lab,cand=prove(a,p,q)
    if cand is None: return lab
    S=S or setup(p,q)
    for c in cand:
        if cert_ok(a,p,q,S,*c): return lab
    return 'FAIL:'+lab
def primes_upto(N):
    s=bytearray([1])*(N+1); s[0]=s[1]=0
    for i in range(2,int(N**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(3,N+1) if s[i]]
def ordm(x):
    k=1; t=2%x
    while t!=1: t=t*2%x; k+=1
    return k
if __name__=='__main__':
    PM=int(sys.argv[1]); QM=int(sys.argv[2]); CAP=int(sys.argv[3]); onlyB=len(sys.argv)>4
    P=primes_upto(QM); cnt={}; ex={}
    for p in P:
        if p>PM: break
        op=ordm(p)
        for q in P:
            if q<=p: continue
            if onlyB and (q+1)%p: continue
            b=v2((p+1)*(q+1)); S=setup(p,q); oq=ordm(q)
            L=op*oq//gcd(op,oq); L=L*2//gcd(L,2)
            for a in range(b+1,b+1+min(L+8,CAP)):
                r=check(a,p,q,S); cnt[r]=cnt.get(r,0)+1
                if r.startswith('FAIL') or r.endswith('?'): ex.setdefault(r,[]).append((a,p,q))
    print('pairs p <',PM,'q <',QM,'a up to one period, cap',CAP,'(only p | q+1)' if onlyB else '')
    for k in sorted(cnt): print('  %-12s %9d'%(k,cnt[k]), ex.get(k,[])[:8])
    print('total',sum(cnt.values()),'failures',sum(v for k,v in cnt.items() if k.startswith('FAIL') or k.endswith('?')))
