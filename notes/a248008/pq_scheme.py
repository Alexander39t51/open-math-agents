# n = 2^a p q in class (d) (a > b = v_2((p+1)(q+1))).  Restricted scheme: each of p, q is U (unmerged)
# or S (merged with exponent 1: sigma(p^2)); 2 is under-merged with exponent j <= v_2(P), j < a.
# P = M_j * prod_U (p+1) * prod_S sigma(p^2);  D0 = 2^j * odd(P) without the U-primes.
# Options D = D0 / d (d odd, d | D0, D > n, v_s(D) >= 1 for s in S).  Critical s: v_s(D) = 1.
# Success: an option with no critical prime, or |X|+1 options with the same critical set X, pairwise
# incongruent mod each x in X (after division by x).
import sys, itertools
PM=int(sys.argv[1]); EXTRA=[int(x) for x in sys.argv[2].split(',')]
pr=[p for p in range(3,PM) if all(p%d for d in range(2,int(p**.5)+1))]
def vp(x,p):
    c=0
    while x%p==0: x//=p; c+=1
    return c
def divisors_small(x,lim):
    return [d for d in range(1,lim+1,2) if x%d==0]
def scheme(a,p,q,DMAX=40):
    n=2**a*p*q
    for S in ((),(p,),(q,),(p,q)):
        U=[x for x in (p,q) if x not in S]
        odd=1
        for x in U: odd*=x+1
        for x in S: odd*=x*x+x+1
        v2=vp(odd,2)
        for j in range(min(v2,a-1),-1,-1):
            P=(2**(a+j+1)-1)*odd
            D0=2**j*(P>>vp(P,2))
            for x in U:
                while D0%x==0: D0//=x
            if D0<=n: continue
            if any(D0%x for x in S): continue
            groups={}
            for d in divisors_small(D0,DMAX):
                D=D0//d
                if D<=n: break
                if any(D%x for x in S): continue
                X=tuple(x for x in S if vp(D,x)==1)
                groups.setdefault(X,[]).append(D)
            if () in groups: return ('plain',S,j,groups[()][0])
            for X,Ds in groups.items():
                # greedy clique
                for comb in itertools.combinations(Ds[:8],len(X)+1):
                    if all(all((A//x-B//x)%x for x in X) for A,B in itertools.combinations(comb,2)):
                        return ('pigeon',S,j,comb)
    return None
tot=0; fail=[]; kinds={}
for i,p in enumerate(pr):
    for q in pr[i+1:]:
        b=vp((p+1)*(q+1),2)
        for ex in EXTRA:
            a=b+ex; tot+=1
            r=scheme(a,p,q)
            if r: kinds[(r[0],len(r[1]))]=kinds.get((r[0],len(r[1])),0)+1
            else: fail.append((a,p,q))
print('primes <',PM,'a - b in',EXTRA,': tested',tot,'kinds',kinds,'fail',len(fail))
print(fail[:40])
