#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT"

mkdir -p "$ROOT/logs"

export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1
export RAYON_NUM_THREADS=1
export PYTHONHASHSEED=0

PY="${PYTHON:-python3}"

echo "=== [0/4] Environment & Core File Checksums (mandatory, fail-closed) ==="
"$PY" --version
if [[ ! -f "$ROOT/code/CORE_SHA256SUMS.txt" ]]; then
  echo "ERROR: missing $ROOT/code/CORE_SHA256SUMS.txt" >&2
  exit 1
fi
(cd "$ROOT/code" && shasum -a 256 -c CORE_SHA256SUMS.txt)

echo ""
echo "=== [1/4] AST & JSON Zero-Floating-Point Static Audit (fail-closed) ==="
"$PY" -B "$ROOT/code/ast_zero_float_audit.py" | tee "$ROOT/logs/ast_zero_float_audit.log"

echo ""
echo "=== [2/4] Authoritative Verifier: verify_conjecture_b_certificate.py (single-core) ==="
if [[ "$(uname -s)" == "Darwin" ]]; then
  nice -n 19 /usr/bin/time -l "$PY" -B "$ROOT/code/verify_conjecture_b_certificate.py" 2>&1 | tee "$ROOT/logs/verifier_stdout.log"
else
  nice -n 19 "$PY" -B "$ROOT/code/verify_conjecture_b_certificate.py" 2>&1 | tee "$ROOT/logs/verifier_stdout.log"
fi

echo ""
echo "=== [3/4] Supplementary Exact Audit: audit_supplements.py (zero-float) ==="
nice -n 19 "$PY" -B "$ROOT/code/audit_supplements.py" 2>&1 | tee "$ROOT/logs/audit_supplements.log"

echo ""
echo "=== [4/4] Strict Gate Assertions ==="
"$PY" -B - <<'PYEOF'
import pathlib, sys

logs = pathlib.Path("logs")
ast_log = (logs / "ast_zero_float_audit.log").read_text(encoding="utf-8")
ver_log = (logs / "verifier_stdout.log").read_text(encoding="utf-8")
sup_log = (logs / "audit_supplements.log").read_text(encoding="utf-8")

checks = [
    ("AST: 12-module transitive closure", "Transitive local import closure: 12 modules (exact match)" in ast_log),
    ("AST: zero-float audit PASS", "[PASS] AST_ZERO_FLOAT_AUDIT_OK" in ast_log),
    ("AST: 7/7 original + 1/1 supp JSON certs float-free", "7/7 original + 1/1 supplementary cert files parsed" in ast_log),
    ("Verifier: Suite 1 PASS", "[PASS] Suite 1:" in ver_log),
    ("Verifier: Suite 2 PASS", "[PASS] Suite 2:" in ver_log),
    ("Verifier: Suite 3 PASS", "[PASS] Suite 3:" in ver_log),
    ("Verifier: Suite 4 PASS", "[PASS] Suite 4:" in ver_log),
    ("Verifier: Suite 5 PASS", "[PASS] Suite 5:" in ver_log),
    ("Verifier: Suite 6 PASS (11/11 XC)", "[PASS] Suite 6:  ALL 11/11 remaining Cross-Pair base cases on FULL 15^4=50,625" in ver_log),
    ("Verifier: Suite 7 PASS (SS_same, PS_same)", "[PASS] Suite 7:  Same-Pair base cases on FULL 15^4=50,625: SS_same(25), PS_same(90)" in ver_log),
    ("Verifier: Suite 8 PASS (Case C 3/3)", "[PASS] Suite 8:  Case C on FULL 15^3=3,375 + 2^m checks: CC_P(5), CC_S(1), CC_S2(1)" in ver_log),
    ("Verifier: Suite 9 PASS (L[2,2,2,2])", "L[2,2,2,2]=[1,10,31,22,-20,16] & all 12 -e=[1,7,12,0,4]" in ver_log),
    ("Verifier: Suite 10 PASS (16/16 tamper)", "[PASS] Suite 10: ALL 16/16 negative tamper tests CAUGHT!" in ver_log),
    ("Verifier: 10/10 SUITES PASSED", "CONJECTURE B CERTIFICATE VERIFIED: 10/10 SUITES PASSED (ZERO FLOATS!)" in ver_log),
    ("Supplements: S1 R2 exact multigraph", "[PASS] S1: R2 verified on 5/5 graphs" in sup_log),
    ("Supplements: S2 9/9 1-separator ids", "[PASS] S2: ALL 9/9 (+ a=v) 1-separator identities exact" in sup_log),
    ("Supplements: S3 60/60 NF table", "[PASS] S3: All 60/60 (endpoint, NF) pairs" in sup_log),
    ("Supplements: S4 Q_t non-separability", "[PASS] S4: Q_t_shift==2, 5x5 ray matrix exact" in sup_log),
    ("Supplements: S5 extra cone guards", "[PASS] S5: 15x15 xc_compose_1m>=0, OPS[P,L,R]>=0, DL_T>=0" in sup_log),
    ("Supplements: S6 L[2,2,2,2] tw dichotomy", "[PASS] S6: L[2,2,2,2] tw=3" in sup_log),
    ("Supplements: S7 cert bytes == 407294", "[PASS] S7: Total certificate bytes = 407294" in sup_log),
    ("Supplements: S8 SS_diag & SPS_diag closure", "[PASS] S8: sym_ac preserves C_PLRP, Same-Pair S sym, SS_diag(4) & SPS_diag(16)" in sup_log),
    ("Supplements: ALL_SUPPLEMENTS_PASSED", "ALL_SUPPLEMENTS_PASSED" in sup_log),
]

failed = [name for name, ok in checks if not ok]
for name, ok in checks:
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}")
if failed:
    print(f"FAILED CHECKS: {failed}", file=sys.stderr)
    sys.exit(1)
print("ALL_GATE_ASSERTIONS_PASSED")
PYEOF

echo "REPRODUCE_ALL_OK"
