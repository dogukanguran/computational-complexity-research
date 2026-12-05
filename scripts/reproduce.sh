#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python_bin="$(printenv RELEASE_PYTHON || printf python3)"
scratch="$(mktemp -d)"
trap 'rm -f "$scratch/audit.txt"; rmdir "$scratch"' EXIT
export PYTHONDONTWRITEBYTECODE=1
lean --version
lake --version
"$python_bin" -c 'import platform, sympy, z3; print(platform.python_version(), sympy.__version__, z3.get_version_string())'
lake build
if ! lake env lean ReleaseAudit.lean > "$scratch/audit.txt"; then
  cat "$scratch/audit.txt" >&2
  exit 1
fi
"$python_bin" scripts/check_audit.py "$scratch/audit.txt"
if [ "$#" -eq 1 ]; then cp "$scratch/audit.txt" "$1"; fi
for suite in BooleanVerification ExactNorm Rectangular; do
  lake env lean "$suite/Examples.lean"
done
"$python_bin" tests/exact_geometry.py
"$python_bin" tests/symbolic_adversarial.py
