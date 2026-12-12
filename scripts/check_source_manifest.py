"""Verify SHA-256 and regular-file coverage of a clean source export."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import stat

MANIFEST = "SHA256SUMS"
ROW = re.compile(r"([0-9a-f]{64})  ([A-Za-z0-9._/-]+)")


def read_manifest(manifest):
    expected = {}
    contents = manifest.read_bytes().decode("ascii")
    rows = contents.removesuffix("\n").split("\n") if contents else []
    for number, line in enumerate(rows, 1):
        match = ROW.fullmatch(line)
        if not match:
            raise ValueError(f"Invalid manifest row {number}")
        digest, name = match.groups()
        parts = name.split("/")
        if name == MANIFEST or any(part in {"", ".", "..", ".git"} for part in parts):
            raise ValueError(f"Invalid manifest path on row {number}: {name}")
        if name in expected:
            raise ValueError(f"Duplicate manifest path: {name}")
        expected[name] = digest
    if not expected:
        raise ValueError("Empty manifest")
    return expected


def raise_walk_error(error):
    raise error


def regular_files(root):
    files = {}
    for directory, dirs, names in os.walk(root, onerror=raise_walk_error):
        for name in sorted(dirs + names):
            path = Path(directory) / name
            relative = path.relative_to(root).as_posix()
            mode = path.lstat().st_mode
            if name == ".git" or not (stat.S_ISDIR(mode) or stat.S_ISREG(mode)):
                raise ValueError(f"Unsupported source entry: {relative!r}")
            if stat.S_ISREG(mode):
                files[relative] = path
    return files


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def verify(root):
    if not stat.S_ISDIR(root.lstat().st_mode):
        raise ValueError("Expected a source directory")
    files = regular_files(root)
    if MANIFEST not in files:
        raise ValueError(f"Missing {MANIFEST}")
    expected = read_manifest(files.pop(MANIFEST))
    missing = sorted(expected.keys() - files.keys())
    extra = sorted(files.keys() - expected.keys())
    if missing or extra:
        raise ValueError(f"File coverage mismatch. Missing: {missing!r}. Unlisted: {extra!r}")
    for name in sorted(expected):
        if sha256(files[name]) != expected[name]:
            raise ValueError(f"SHA-256 mismatch: {name}")
    return len(expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="clean extracted source root")
    args = parser.parse_args()
    try:
        count = verify(args.root)
    except (OSError, ValueError) as error:
        parser.exit(1, f"Source manifest verification failed: {error}\n")
    print(f"Verified exact SHA-256 coverage of {count} source files.")


if __name__ == "__main__":
    main()
