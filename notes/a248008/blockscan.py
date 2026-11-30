# search closed-form witnesses m = num*(q+1)/den - n for n = 2^a*M*q, per residue class of q mod MOD
import sys
from math import gcd
a=int(sys.argv[1]); M=2**(2*a+1)-1; B=2**a*M; MOD=int(sys.argv[2]); merged=len(sys.argv)>3
def isp(n):
    if n<2: return False
    p=2
    while p*p<=n:
        if n%p==0: return False
        p+=1
    return True
PR=[p for p in range(2,40000) if isp(p)]
def sig(n):
    s=1
    for p in PR:
        if p*p>n: break
        if n%p==0:
            t=1
            while n%p==0: n//=p; t=t*p+1
            s*=t
    if n>1: s*=n+1
    return s
def divs(n):
    d=[1];p=2
    while p*p<=n:
        if n%p==0:
            e=0
            while n%p==0: n//=p;e+=1
            d=[x*p**i for x in d for i in range(e+1)]
        p+=1
    if n>1: d=[x*y for x in d for y in (1,n)]
    return sorted(d)
nums=set()
sM = (M*M+M+1) if merged else (M+1)
for k in range(2*a-1,2*a+12):
    for d in divs(24*(2**(k+1)-1)*sM): nums.add(d)
nums=sorted(nums)
dens=[1,2,3,4,6,8,12,16,24,32,48] + ([M*x for x in (1,2,3,4,6,8,12,16,24)] if merged else [])
classes=[r for r in range(1,MOD,2) if gcd(r,MOD)==1 and (r%48==1 or MOD%48 or merged)]
un=[]
for r in classes:
    qs=[q for q in PR if q%MOD==r and q>300 and q!=M and (((q+1)%M==0)==merged)][:25]
    if not qs: continue
    found=None
    for den in dens:
        if any((q+1)*1 % 1 for q in qs): pass
        for num in nums:
            if num*(qs[0]+1)%den: continue
            if num/den <= B*0.999: continue
            if num/den > 400*B: break
            ok=True
            for q in qs:
                if num*(q+1)%den: ok=False;break
                m=num*(q+1)//den-B*q
                if m<=0 or sig(m*B*q)%(m+B*q): ok=False;break
            if ok: found=(num,den);break
        if found: break
    if found: print(r,"D =",found[0],"(q+1) /",found[1])
    else: un.append(r)
print("uncovered classes mod",MOD,":",un)
