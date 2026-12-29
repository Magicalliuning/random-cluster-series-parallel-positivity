#!/usr/bin/env bash
set -euo pipefail
# Standalone check script (requires prebuilt OMAStatements/S_* and OMAReductions/R_*_R2 in LEAN_PATH).
lean --version
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true R2H2R1.lean
