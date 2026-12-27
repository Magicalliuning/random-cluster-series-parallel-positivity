"""One allowed Boolean is a checked description of the residue modulus.
All other fields go through the generic exact-data validators unaltered."""
import json
from fractions import Fraction as F
from readlaw import grid
if not __debug__:raise RuntimeError('assertions required')
def read_exact_record(text,*,pairs,no_float,no_const,no_bool):
    j=json.loads(text,object_pairs_hook=pairs,parse_float=no_float,parse_constant=no_const)
    if type(j) is not dict:raise ValueError("expected an object")
    key='total_exceeds_residue_modulus'
    if 'sha256_wide' in j or 'sha256_rational' in j:
        flag=j.pop(key)
        if type(flag) is not bool:raise ValueError('expected a Boolean overflow flag')
        for s in ('scaled_Z','modulus','total_residue'):
            if type(j[s]) is not int:raise ValueError(s)
        z,u,r=(j[s] for s in ('scaled_Z','modulus','total_residue'))
        if u!=1<<(256 if 'sha256_rational' in j else 192) or z<=0 or z%u!=r or (z>=u)!=flag:
            raise ValueError('inconsistent total, modulus, residue or overflow flag')
        h=1/(1+F(j['t']))
        if not 0<F(j['event_cap'])==z*(1-2*h**3+h**5)<u:raise ValueError('event cap')
    elif key in j:raise ValueError('unexpected flag')
    no_bool(j)
    if type(j['index']) is not int or not 0<=j['index']<len(grid()):raise ValueError('index')
    if (F(j['q']),F(j['t']))!=grid()[j['index']]:raise ValueError('grid parameters')
    if type(j['scale']) is not int or j['scale']<=0:raise ValueError('scale')
    if 'sha256_wide' in j or 'sha256_rational' in j:j[key]=flag
    return j
