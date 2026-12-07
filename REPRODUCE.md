# Reproduction

Use Git, Bash, curl, Elan and Python 3. With Elan and its command directory on PATH, run from the source root:

~~~sh
elan toolchain install "$(cat lean-toolchain)"
lean --version
lake --version
lake exe cache get
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
RELEASE_PYTHON=.venv/bin/python bash scripts/reproduce.sh /tmp/complexity-theorem-audit.txt
~~~

If Elan is absent, install it from its published installer and add its bin directory to PATH. The toolchain name is leanprover/lean4:v4.19.0. Keep the supplied Lake manifest. The reproducibility script checks actual Git revisions; avoid updating the manifest to different revisions. Offline replay requires matching checkouts in .lake/packages and either sufficient time to build Mathlib or its exact cached artifacts. [Elan installation](https://github.com/leanprover/elan)

The script runs lake build, elaborates ReleaseAudit.lean, validates the complete theorem inventory and transitive axioms, checks all Lake pins, and runs the three Lean examples and both Python scripts. Its optional argument saves the raw theorem types and axiom report. The local replay is independent of the remote CI service. The executable and symbolic checks exercise finite inputs or specified constraints. For a ZIP snapshot or a tagged Git checkout, verify the matching manifest from its root:

~~~sh
shasum -a 256 -c SHA256SUMS
~~~
