"""WSL only. Compare an incoming uncompressed tar stream to the selected WSL
files. Never extract the archive. Output SHA-256 lines for the checked entries.
With --manifest the local signing list rather than file contents is compared."""
import sys, pathlib, hashlib, tarfile, argparse, re
P=pathlib.Path
parser=argparse.ArgumentParser()
parser.add_argument('--manifest')
parser.add_argument('--complete',action='store_true')
parser.add_argument('--receipt')
args=parser.parse_args()
def load(path):
    v={}
    for s in P(path).read_text().splitlines():
        z,w=s.split('  ',1)
        if not re.fullmatch('[0-9a-f]{64}',z) or w in v:raise ValueError(('bad manifest',w))
        v[w]=z
    return v
def digest(f):
    h=hashlib.sha256()
    while a:=f.read(256*1024):h.update(a)
    return h.hexdigest()
wanted=load(args.manifest) if args.manifest else None
out={};total=0
with tarfile.open(mode='r|',fileobj=sys.stdin.buffer,bufsize=256*1024) as stream:
    for h in stream:
        if h.isdir():continue
        p=P(h.name);s=p.as_posix()
        if '..' in p.parts or p.is_absolute() or s in out or not h.isfile():raise ValueError(('invalid entry',s))
        if not p.resolve().is_relative_to(P.cwd()):raise ValueError(('outside working directory',s))
        if wanted is not None:w=wanted[s]
        else:
            if not p.is_file() or p.stat().st_size!=h.size:raise ValueError(('missing or different size',s))
            with p.open('rb') as f:w=digest(f)
        with stream.extractfile(h) as f:z=digest(f)
        if w!=z:raise ValueError(('hash mismatch',s,w,z))
        out[s]=z;total+=h.size
        if h.size>16*1024*1024:print('STREAM_CHECKED',s,z,flush=True)
while sys.stdin.buffer.read(262144):pass
if not out or (args.complete and (wanted is None or out!=wanted)):raise ValueError(('incomplete',len(out)))
if args.receipt:
    q=P(args.receipt)
    assert q.parent==P('check') and re.fullmatch('[A-Za-z0-9_.-]+',q.name)
    raw=''.join(out[s]+'  '+s+'\n' for s in sorted(out))
    if q.exists():assert q.read_text()==raw
    else:
        with q.open('x') as fp:fp.write(raw)
print('STREAM_VERIFIED',len(out),'files',total,'bytes',flush=True)
