"""Audit the 256-bit operators and choose uniquely recoverable grid points."""
from pathlib import Path
from fractions import Fraction as F
from readlaw import grid
import math
M=1<<256
r=Path('check/gray_products.txt').read_text().splitlines()
assert len(r)==200
for row in r:
    a,b,c,d,e=map(int,row.split())
    assert 0<=a<M and 0<=b<M and c==(a+b)%M and d==a*b%M and e==a*(b%(1<<128))%M
print('RATIONAL_ARITHMETIC_TEST',len(r),flush=True)
tab=[tuple(map(int,v.split())) for v in Path('results/Gray.Z').read_text().splitlines()]
for i,(q,t) in enumerate(grid()):
    if not q or q.numerator!=1 or t.denominator!=1 or t>10 or q.denominator>100:continue
    z=q*t;Q=q.denominator;b=z.denominator
    if Q%(b*b):continue
    assert (1+t)**27<(1<<94)
    total=sum(v*q**h*t**k for k,h,v in tab)
    assert total.denominator==1
    a=1/(1+t)
    print('RATIONAL_OPTIONS',i,q,t,int(total).bit_length(),'args',Q,z.numerator,b,'unique',total*(1-2*a**3+a**5)<M,flush=True)

for i,(q,t) in enumerate(grid()):
    if (q,t) not in ((F(4,9),F(3,2)),(F(3,4),F(2))):continue
    z=q*t;num=q.numerator;Q=q.denominator;b=z.denominator
    assert not Q%(b*b) and num**15*(1+t)**27<2**94
    total=sum(v*q**h*t**k for k,h,v in tab)*num**54
    assert total.denominator==1 and 0<total<M
    print('PLUS_OPTIONS',i,q,t,int(total).bit_length(),'args',Q,z.numerator,b,num,'unique',total<M,flush=True)
