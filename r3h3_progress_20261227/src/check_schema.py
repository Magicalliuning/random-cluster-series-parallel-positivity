"""Test strict JSON, and the single self-checking metadata flag."""
from pathlib import Path
import json
import gray_boundary,audit_tail,flow,cage_audit,cage6_audit
if not __debug__:raise RuntimeError('assertions required')
def rejects(f,s):
    try:f(s)
    except (ValueError,KeyError,TypeError,AssertionError):return 1
    raise AssertionError((f,s[:80]))
bad=pos=0
for mod in (gray_boundary,audit_tail,flow,cage_audit,cage6_audit):
    f=mod._load_strict_json
    for s in ('{"x":0,"x":0}','{"x":[0,1.0]}','{"x":[true]}','{"x":NaN}','{"x":-Infinity}','{"x":false}'):
        bad+=rejects(f,s)
    assert f('{"x":[0,1,"1/4"]}')=={'x':[0,1,'1/4']};pos+=1
records=0
for p in sorted(Path('results').glob('Gray.g*.json')):
    s=p.read_text();obj=json.loads(s);records+=1
    for mod in (gray_boundary,audit_tail):
        f=mod._load_gray_record
        assert f(s)==obj;pos+=1
        bad+=rejects(f,s[:1]+'"index":0,'+s[1:])
        for k,v in (('scale',True),('q',0.5),('index',False),('scale',0),('index',-1)):
            bad+=rejects(f,json.dumps(dict(obj,**{k:v})))
        key='total_exceeds_residue_modulus'
        if key in obj:
            for k,v in ((key,int(obj[key])),(key,not obj[key]),('total_residue',obj['total_residue']+1),('modulus',1),('event_cap','1/2')):
                bad+=rejects(f,json.dumps(dict(obj,**{k:v})))
        else:bad+=rejects(f,json.dumps(dict(obj,**{key:False})))
assert records>=8
print('SCHEMA_OK',records,'records',pos,'accepts',bad,'rejects',flush=True)
