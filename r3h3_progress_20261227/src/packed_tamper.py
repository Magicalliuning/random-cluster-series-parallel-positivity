"""Tamper with one copy of a law. Keep all four event counts nonnegative
and preserve Z coefficient by coefficient. The original is opened read-only."""
from pathlib import Path
import subprocess,hashlib,struct
name='Heawood'
original=Path('laws/Heawood.bin')
raw=bytearray(original.read_bytes())
sha=lambda x: hashlib.sha256(x).hexdigest()
h=sha(raw)
Z=struct.unpack_from('<1280Q',raw)
index=struct.unpack_from('<I',raw,1280*8)[0]
j=1280*8+24
assert Z[0]==1 and raw[j]==0
# Reclassify the empty edge set from 00 to 10. It is an algebraically
# detectable change which keeps each total count valid and Z unchanged.
raw[j]=1
path=Path('check/Heawood.tamper.bin')
path.parent.mkdir(exist_ok=True)
if path.exists():assert path.read_bytes()==raw
else:
    with path.open('xb') as f:f.write(raw)
cmd=['./packed','--alternate',name]
passed=subprocess.run(cmd+[str(original)],text=True,capture_output=True,check=True)
assert 'GMP_OK' in passed.stdout
failed=subprocess.run(cmd+[str(path)],text=True,capture_output=True)
assert failed.returncode==3 and 'GMP_REJECT' in failed.stderr
assert sha(original.read_bytes())==h
print('ORIGINAL',h,passed.stdout.strip())
print('COPY',sha(raw),'offset',j,'record',index,'mutated 00->10 t^0 q^0',failed.stderr.strip())
print('TAMPER_REJECTED=1 original_unchanged=1')
