#!/usr/bin/env python3
"""Fail-closed AST & JSON zero-floating-point audit for code/.

Checks:
1. All Python modules imported by verify_conjecture_b_certificate.py (direct and
   transitive: 12 modules total) plus audit_supplements.py contain:
   - zero imports/references to float, numpy, scipy, math, cmath, decimal, sympy,
     cvxpy, pulp, ortools, gurobipy, z3, mpmath;
   - zero float literals, zero float() calls, zero random/uniform/gauss/sqrt/exp/log
     attribute calls, zero true-division '/' operators — EXCEPT for:
       (a) pathlib.Path '/' string literal (HERE / "certs", CERTS / "*.json");
       (b) exact rational Fraction(...) / int division;
       (c) strictly pinned non-proof dead-code / smoke-test sites:
           - verify_conjecture_b_certificate.py:1273 (rng.random() < 0.5 in
             Suite 9's random SP multigraph generator, never entering any proof
             or certificate check);
           - final_solve_2.py:main() (never imported or executed: we verify
             via AST that verify_conjecture_b_certificate.py imports ONLY
             make_LR_2A from final_solve_2, make_LR_2A is 100% pure integer, and
             final_solve_2 calls main() only under `if __name__ == "__main__":`).
2. All 7 JSON certificates in code/certs/ parse with zero float objects and zero
   NaN/Infinity constants.
"""
from __future__ import annotations

import ast
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
CERTS = HERE / "certs"
CERTS_SUPP = HERE / "certs_supp"

FORBIDDEN_MODS = {
    "numpy", "scipy", "math", "cmath", "decimal", "sympy",
    "cvxpy", "pulp", "ortools", "gurobipy", "z3", "mpmath", "importlib",
}
FORBIDDEN_NAMES = FORBIDDEN_MODS | {"float", "eval", "exec", "pow"}
FORBIDDEN_ATTRS = {"random", "uniform", "gauss", "sqrt", "exp", "log", "sin", "cos"}


def is_allowed_truediv(fname: str, node: ast.BinOp) -> bool:
    if fname in ("verify_conjecture_b_certificate.py", "audit_supplements.py"):
        if (
            isinstance(node.left, ast.Name)
            and node.left.id in ("HERE", "CERTS", "CERTS_SUPP")
            and isinstance(node.right, ast.Constant)
            and isinstance(node.right.value, str)
        ):
            return True
        if (
            fname == "verify_conjecture_b_certificate.py"
            and isinstance(node.left, ast.Call)
            and isinstance(node.left.func, ast.Name)
            and node.left.func.id == "Fraction"
        ):
            return True
    return False


def is_in_func(tree: ast.Module, target_node: ast.AST, func_name: str) -> bool:
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name == func_name:
            for sub in ast.walk(node):
                if sub is target_node:
                    return True
    return False


def check_final_solve_2_isolation(v_tree: ast.Module, fs2_tree: ast.Module) -> None:
    imported = []
    for node in ast.walk(v_tree):
        if isinstance(node, ast.ImportFrom) and node.module == "final_solve_2":
            imported.extend(a.name for a in node.names)
        elif isinstance(node, ast.Import):
            for a in node.names:
                if a.name == "final_solve_2":
                    raise AssertionError("verify_conjecture_b_certificate.py bare-imports final_solve_2")
    assert imported == ["make_LR_2A"], f"Unexpected imports from final_solve_2: {imported}"

    # Ensure top-level statements in final_solve_2 do not call main() outside __main__ guard
    for stmt in fs2_tree.body:
        if isinstance(stmt, ast.If):
            t = stmt.test
            is_main_guard = (
                isinstance(t, ast.Compare)
                and isinstance(t.left, ast.Name)
                and t.left.id == "__name__"
                and len(t.ops) == 1
                and isinstance(t.ops[0], ast.Eq)
                and len(t.comparators) == 1
                and isinstance(t.comparators[0], ast.Constant)
                and t.comparators[0].value == "__main__"
            )
            if is_main_guard:
                continue
        if isinstance(stmt, ast.FunctionDef) and stmt.name == "main":
            continue
        for sub in ast.walk(stmt):
            if isinstance(sub, ast.Name) and sub.id == "main":
                raise AssertionError(f"final_solve_2.py references main outside __main__ at line {sub.lineno}")


def audit_py_file(path: pathlib.Path, v_tree: ast.Module) -> tuple[list[str], list[str]]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    fname = path.name
    if fname == "final_solve_2.py":
        check_final_solve_2_isolation(v_tree, tree)

    violations: list[str] = []
    allowlisted: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                root = a.name.split(".")[0]
                if root in FORBIDDEN_MODS:
                    violations.append(f"{fname}:{node.lineno}: import {a.name}")
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in FORBIDDEN_MODS:
                violations.append(f"{fname}:{node.lineno}: from {node.module} import ...")
        elif isinstance(node, ast.Name) and node.id in FORBIDDEN_NAMES:
            violations.append(f"{fname}:{node.lineno}: name {node.id!r}")
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            if fname == "verify_conjecture_b_certificate.py" and node.lineno == 1273 and node.value == 0.5:
                allowlisted.append(f"{fname}:{node.lineno}: float literal 0.5 (Suite 9 random SP generator)")
            elif fname == "final_solve_2.py" and is_in_func(tree, node, "main"):
                allowlisted.append(f"{fname}:{node.lineno}: float literal {node.value} (dead final_solve_2.main)")
            else:
                violations.append(f"{fname}:{node.lineno}: float literal {node.value}")
        elif isinstance(node, ast.Attribute) and node.attr in FORBIDDEN_ATTRS:
            if fname == "verify_conjecture_b_certificate.py" and node.lineno == 1273 and node.attr == "random":
                allowlisted.append(f"{fname}:{node.lineno}: attr .random (Suite 9 random SP generator)")
            elif fname == "final_solve_2.py" and is_in_func(tree, node, "main"):
                allowlisted.append(f"{fname}:{node.lineno}: attr .{node.attr} (dead final_solve_2.main)")
            else:
                violations.append(f"{fname}:{node.lineno}: attr .{node.attr}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if is_allowed_truediv(fname, node):
                continue
            violations.append(f"{fname}:{node.lineno}: true division '/'")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                violations.append(f"{fname}:{node.lineno}: negative exponent '** -'")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "Fraction":
            if node.args and isinstance(node.args[0], ast.Constant) and isinstance(node.args[0].value, str):
                import re
                if not re.fullmatch(r"-?\d+(/\d+)?", node.args[0].value):
                    violations.append(f"{fname}:{node.lineno}: suspicious Fraction({node.args[0].value!r})")
    return violations, allowlisted


def audit_jsons() -> tuple[list[str], list[str]]:
    import re

    def reject_float(s: str):
        raise ValueError(f"float token {s!r} in JSON")

    def reject_const(s: str):
        raise ValueError(f"constant token {s!r} in JSON")

    def check_strings(obj, fname: str):
        if isinstance(obj, str):
            if re.fullmatch(r"[0-9.\-+eE/]+", obj) and not re.fullmatch(r"\d+(/\d+)?", obj):
                raise ValueError(f"non-canonical numeric string {obj!r} in {fname}")
        elif isinstance(obj, dict):
            for v in obj.values():
                check_strings(v, fname)
        elif isinstance(obj, list):
            for v in obj:
                check_strings(v, fname)

    checked = []
    for p in sorted(CERTS.glob("*.json")):
        txt = p.read_text(encoding="utf-8")
        obj = json.loads(txt, parse_float=reject_float, parse_constant=reject_const)
        check_strings(obj, p.name)
        checked.append(f"{p.name} ({len(txt.encode('utf-8'))} B)")
    assert len(checked) == 7, f"Expected 7 JSON certificates, found {len(checked)}"

    supp_checked = []
    for p in sorted(CERTS_SUPP.glob("*.json")):
        txt = p.read_text(encoding="utf-8")
        obj = json.loads(txt, parse_float=reject_float, parse_constant=reject_const)
        check_strings(obj, p.name)
        supp_checked.append(f"{p.name} ({len(txt.encode('utf-8'))} B)")
    assert len(supp_checked) == 1, f"Expected 1 supplementary JSON cert, found {len(supp_checked)}"
    return checked, supp_checked


def main() -> int:
    # 1. Verify full transitive local import closure of verify_conjecture_b_certificate.py
    seen: set[str] = set()
    queue = ["verify_conjecture_b_certificate"]
    while queue:
        mod = queue.pop(0)
        if mod in seen:
            continue
        p = HERE / f"{mod}.py"
        assert p.exists(), f"Missing local module {p}"
        seen.add(mod)
        tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
        for node in ast.walk(tree):
            if isinstance(node, ast.ImportFrom) and node.module and (HERE / f"{node.module}.py").exists():
                if node.module not in seen:
                    queue.append(node.module)
            elif isinstance(node, ast.Import):
                for a in node.names:
                    if (HERE / f"{a.name}.py").exists() and a.name not in seen:
                        queue.append(a.name)

    expected_mods = {
        "verify_conjecture_b_certificate", "explore_sp", "sp_lib", "test_2mark_sp",
        "check_tubes_and_xc", "prove_tubes_and_4block", "solve_slice_exact",
        "verify_grand_theorem", "final_solve_2", "analyze_same_pair",
        "check_all_4_cases", "discover_cones",
    }
    assert seen == expected_mods, f"Import closure mismatch: {sorted(seen)} vs {sorted(expected_mods)}"

    v_tree = ast.parse((HERE / "verify_conjecture_b_certificate.py").read_text(encoding="utf-8"))
    py_files = sorted(HERE / f"{m}.py" for m in seen) + [HERE / "audit_supplements.py"]

    all_violations: list[str] = []
    all_allow: list[str] = []
    clean_files: list[str] = []
    for p in py_files:
        assert p.exists(), f"Missing file {p}"
        v, a = audit_py_file(p, v_tree)
        all_violations.extend(v)
        all_allow.extend(a)
        if not v and not a:
            clean_files.append(p.name)

    jsons, supp_jsons = audit_jsons()

    print(f"[AST] Transitive local import closure: {len(seen)} modules (exact match)")
    print(f"[AST] Completely clean modules (0 hits, 0 allowlisted): {len(clean_files)} -> {', '.join(clean_files)}")
    print(f"[AST] Allowlisted non-proof sites: {len(all_allow)}")
    s9 = [x for x in all_allow if x.startswith("verify_conjecture_b_certificate.py")]
    fs = [x for x in all_allow if x.startswith("final_solve_2.py")]
    print(f"      - verify_conjecture_b_certificate.py (Suite 9 random SP generator): {len(s9)} AST nodes (line 1273: rng.random() < 0.5)")
    print(f"      - final_solve_2.py (unreachable dead main(), only make_LR_2A imported): {len(fs)} AST nodes")
    print(f"[JSON] 7/7 original + 1/1 supplementary cert files parsed (parse_float=REJECT, canonical rational strings): {len(jsons)}+{len(supp_jsons)} files")

    if all_violations:
        print("[FAIL] Forbidden floating-point/solver constructs detected:", file=sys.stderr)
        for v in all_violations:
            print(f"  - {v}", file=sys.stderr)
        return 1

    print("[PASS] AST_ZERO_FLOAT_AUDIT_OK (0 proof-chain floats, 0 external solvers, 0 JSON floats)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
