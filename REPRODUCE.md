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

The script runs lake build, elaborates ReleaseAudit.lean, validates the complete theorem inventory and transitive axioms, checks all Lake pins, and runs the three Lean examples and both Python scripts. Its optional argument saves the raw theorem types and axiom report. The local replay is independent of the remote CI service. The executable and symbolic checks exercise finite inputs or specified constraints.

## Verify a source export

Extract the release source archive into an empty directory. Use a trusted copy of the verifier from a reviewed source, then pass the extracted source root containing `SHA256SUMS` as its sole argument:

~~~sh
python3 /path/to/trusted/check_source_manifest.py /path/to/extracted-source
~~~

The [verifier](scripts/check_source_manifest.py) uses Python 3.9 or later and its standard library. It requires a clean, static export and checks every regular file, including hidden files. It reads the release's ASCII, LF-delimited manifest, excludes the root manifest itself and rejects symlinks, Git metadata, missing files, and unlisted files. Run it before replay generates local build artifacts. For a local Git snapshot, export the desired tag with `git archive` and verify the extracted root. Obtain the archive and manifest from a trusted release source. A matching manifest establishes file consistency only.

The verifier's regression suite runs separately with `python3 tests/test_source_manifest.py`.
