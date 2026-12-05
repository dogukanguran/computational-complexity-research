"""Check that the release audit covers the exact source inventory and uses standard axioms."""
import csv
import json
from pathlib import Path
import re
import subprocess
import sys

log = Path(sys.argv[1]).read_text()
with Path("verification/theorem-index.tsv").open() as handle:
    expected = list(csv.DictReader(handle, delimiter="\t"))
seen = {}
for name, axioms in re.findall(r"^'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)$", log, re.M):
    assert name not in seen, name
    seen[name] = set(axioms.split(", ")) if axioms else set()
assert list(seen) == [item["declaration"] for item in expected], set(seen) ^ {i["declaration"] for i in expected}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for item in expected:
    name = item["declaration"]
    assert seen[name] <= allowed, (name, seen[name])
    assert re.search(r"^"+re.escape(name)+r"(?:\s|$)", log, re.M), name
    assert Path(item["source"]).is_file()
for path in Path(".").glob("*.lean"):
    assert not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b|^\s*(?:private\s+)?axiom\b|#eval!", path.read_text(), re.M), path
for root in ("BooleanVerification", "ExactNorm", "Rectangular", "ResearchSupport"):
    for path in Path(root).glob("*.lean"):
        assert not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b|^\s*(?:private\s+)?axiom\b|#eval!", path.read_text(), re.M), path
manifest = json.loads(Path("lake-manifest.json").read_text())
for pin in manifest["packages"]:
    root = Path(manifest["packagesDir"])/pin["name"]
    head = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
    assert head == pin["rev"], pin["name"]
print(f"{len(seen)} elaborated theorem types and transitive axiom sets verified")
print(f"{len(manifest['packages'])} external Lake pins verified")
