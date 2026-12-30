#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if command -v sha256sum >/dev/null; then
  sha256sum -c SHA256SUMS
else
  shasum -a 256 -c SHA256SUMS
fi
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=2
lean --version
while read -r _ f; do
  name=$(basename "$f" .lean)
  lean -j2 -t0 -M7600 -DwarningAsError=true -R "$(dirname "$f")" -o "$out/$name.olean" "$f" | tee "$out/$name.log"
done < SHA256SUMS
python3 - "$out/PortAudit.log" <<'PY'
from pathlib import Path
import sys,re
source=Path("PortAudit.lean").read_text()
data=Path(sys.argv[1]).read_text()
names=re.findall(r"^#print axioms (\S+)", source, re.M)
assert len(set(names))==len(names)==73
for n in names:
    m=re.search(r"^'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", data, re.M)
    if not m or (m[1] and not set(m[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'}):
        raise SystemExit("Unexpected or missing axiom report for "+n)
print("PASS",len(names),"axiom reports")
PY
