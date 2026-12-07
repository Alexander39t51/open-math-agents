from sympy import factorint, divisor_sigma, isprime
from math import gcd
def wit(a):
    p=2*a+1
    if a%2==1 and a%5!=0: return ('I', 2**(a+3)*(71*4**(a-1)-1))
    if a%2==1 and a%5==0: return ('II', 2**(a+1)*((4**a+1)//5))
    if a%2==0 and a%3==2 and p%5!=0: return ('III', 2**(a+1)*((11*4**a-1)//7))
    return None
# true check for small Mersenne primes
for p in (7,17,19,31,89,107):
    a=(p-1)//2; M=2**p-1; n=2**a*M
    w=wit(a)
    if not w: print(p,"no case (p=1 mod 3 & 1 mod 4 -> old theorem)"); continue
    case,m=w
    s=1
    for q,e in factorint(m*n,limit=10**7).items(): s*=(q**(e+1)-1)//(q-1)
    print(p,case,(s%(m+n)==0))
# certificate check on formal a
bad=0;cnt=0
for a in range(3,3000):
    w=wit(a)
    if not w: continue
    case,m=w; p=2*a+1; M=2**p-1; n=2**a*M; D=m+n; cnt+=1
    ok=True
    if case=='I':
        X=71*4**(a-1)-1
        ok&=(m==2**(a+3)*X and X%2==1 and X%5==0 and X%25!=0 and (X//5)%3==2 and X%M!=0)
        ok&=(D==2**a*9*(2**(p+3)-1))
    elif case=='II':
        X=(4**a+1)//5; y=4**(a//5); F=y+1; G=X//F
        ok&=((4**a+1)%5==0 and X%F==0 and gcd(F,G)==1 and F%3==2 and X%2==1 and gcd(X,M)==1)
        ok&=(D==2**a*3*((2**(p+1)-1)//5) and (2**(p+1)-1)%5==0)
    else:
        X=(11*4**a-1)//7
        ok&=((11*4**a-1)%7==0 and X%2==1 and X%5==0 and X%25!=0 and (X//5)%3==2 and X%M!=0)
        ok&=(D==2**a*9*((2**(p+1)-1)//7) and (2**(p+1)-1)%7==0)
    if not ok: bad+=1; print("BAD",a,case)
print("checked",cnt,"bad",bad)
# coverage: a = 2 mod 3 all covered?
print([a for a in range(3,3000) if a%3==2 and (2*a+1)%5 and wit(a) is None][:10])
