"""Use only exact rational grid points. Perfect squares include exact t=q^(-1/2)."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
qs=list(map(F,'0 1/1000000000000 1/100000000 1/1000000 1/10000 1/1000 1/100 1/25 1/20 1/10 1/4 4/9 1/2 16/25 3/4 81/100 9/10 49/50 999/1000 999999/1000000'.split()))
ts=set(map(F,'1/10000 1/1000 1/100 1/20 1/10 1/5 1/3 1/2 2/3 4/5 9/10 1 11/10 5/4 3/2 7/4 2 5/2 3 4 5 8 10 16 25 50 100 200 500 1000 10000 1000000 1000000000'.split()))
lines=[]
for q in qs:
    pts=set(ts)
    if q:
        # rational floor of sqrt(1/q) to 9 digits after decimal
        r=F(isqrt(10**18*q.denominator//q.numerator),10**9)
        pts|={r*c for c in map(F,'4/5 1 5/4'.split())}
        pts|={c/q for c in map(F,'1 5/4 3/2 7/4 2'.split())}
    for t in sorted(pts):
        lines.append(f'{len(lines)} {q.numerator} {q.denominator} {t.numerator} {t.denominator}')
Path('data/grid.txt').write_text('\n'.join(lines)+'\n')
print(len(lines),len(qs),len(ts),max(F(*map(int,s.split()[3:])) for s in lines))
