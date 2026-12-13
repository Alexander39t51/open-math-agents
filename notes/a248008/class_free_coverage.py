import sys, math
from collections import Counter
N=int(sys.argv[1])
spf=list(range(N+1))
for i in range(2,int(N**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,N+1,i):
            if spf[j]==j: spf[j]=i
st=Counter(); ex={}
for n in range(6,N+1):
    m=n; P=[]; sq=True
    while m>1:
        p=spf[m]; m//=p
        if m%p==0: sq=False;break
        P.append(p)
    if not sq or len(P)<2: continue
    g=math.gcd(n,6)
    st[(g,'total')]+=1
    old = all(p%6==5 for p in P)
    if old: st[(g,'old class_all (5 mod 6)')]+=1
    T=[]
    for y in reversed(P):
        if not any((z+1)%y==0 for z in T): T.append(y)
    sV=math.prod(z+1 for z in T)
    A=[x for x in P if x not in T]
    M=[x for x in A if sV%(x*x)]
    star=not any((x*x+x+1)%p==0 for x in A for p in P if p!=x)
    k1 = (2 not in T) and star and all(sV%(x*x)==0 for x in A if x<5) and ((not M) or (sV%4==0 and (2 not in P or sV%16==0)))
    k2 = (2 not in T) and star and (2 not in P or sV%8==0) and len(M)%2==1
    if k1: st[(g,'kernel thm (L=4)')]+=1
    if k2: st[(g,'kernel thm odd (L=2)')]+=1
    if k1 or k2: st[(g,'either new')]+=1
    else:
        why = 'star fails' if not star else ('2 critical/low 2-power' if 2 in P else ('|M| even, 3 critical or 4 not| sV'))
        st[(g,'  left: '+why)]+=1
        ex.setdefault((g,why),[]).append(n) if len(ex.get((g,why),[]))<6 else None
tot=sum(v for k,v in st.items() if k[1]=='total'); cov=sum(v for k,v in st.items() if k[1]=='either new')
for k in sorted(st): print(k, st[k], round(100*st[k]/st[(k[0],'total')],1))
print('all squarefree with >=2 primes:', tot, 'covered', cov, round(100*cov/tot,1))
for k,v in ex.items(): print(k,v)
