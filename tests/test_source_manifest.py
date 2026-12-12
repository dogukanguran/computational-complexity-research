"""Exercise the source manifest command against local temporary exports."""

import hashlib
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

CHECKER = Path(__file__).resolve().parents[1] / "scripts" / "check_source_manifest.py"
DATA = {"data.txt": b"first\n", ".meta/info": b"second\n"}


def row(name, content=b""):
    return f"{hashlib.sha256(content).hexdigest()}  {name}\n"


class SourceManifestTest(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        for name, content in DATA.items():
            target = self.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(content)
        self.manifest = self.root / "SHA256SUMS"
        self.rows = "".join(row(name, content) for name, content in DATA.items())
        self.manifest.write_text(self.rows, encoding="ascii")

    def check(self, result, message):
        run = subprocess.run(
            [sys.executable, str(CHECKER), str(self.root)], capture_output=True, text=True
        )
        self.assertEqual(run.returncode, result, run)
        self.assertIn(message, run.stdout if result == 0 else run.stderr)

    def test_clean_export_includes_hidden_files(self):
        self.check(0, "2 source files")

    def test_omitted_row(self):
        self.manifest.write_text(row("data.txt", DATA["data.txt"]), encoding="ascii")
        self.check(1, "Unlisted: ['.meta/info']")

    def test_unlisted_file(self):
        (self.root / "extra").touch()
        self.check(1, "Unlisted: ['extra']")

    def test_missing_file(self):
        (self.root / "data.txt").unlink()
        self.check(1, "Missing: ['data.txt']")

    def test_modified_file(self):
        (self.root / "data.txt").write_bytes(b"changed\n")
        self.check(1, "SHA-256 mismatch: data.txt")

    def test_duplicate_path(self):
        self.manifest.write_text(self.rows * 2, encoding="ascii")
        self.check(1, "Duplicate manifest path")

    def test_invalid_paths(self):
        for name in ("/outside", "../outside", "./data.txt", "a//b", ".git/config", "SHA256SUMS"):
            with self.subTest(name=name):
                self.manifest.write_text(row(name), encoding="ascii")
                self.check(1, "Invalid manifest path")

    def test_malformed_row(self):
        self.manifest.write_text("not-a-digest  data.txt\n", encoding="ascii")
        self.check(1, "Invalid manifest row")

    def test_invalid_line_separator(self):
        self.manifest.write_bytes(self.rows.replace("\n", "\x1c").encode("ascii"))
        self.check(1, "Invalid manifest row")

    def test_non_ascii_manifest(self):
        self.manifest.write_bytes(b"\xff")
        self.check(1, "verification failed")

    def test_empty_manifest(self):
        self.manifest.write_bytes(b"")
        self.check(1, "Empty manifest")

    def test_no_manifest(self):
        self.manifest.unlink()
        self.check(1, "Missing SHA256SUMS")

    def test_symlink_file(self):
        (self.root / "alias").symlink_to(self.root / "data.txt")
        self.check(1, "Unsupported source entry: 'alias'")

    def test_symlink_directory(self):
        (self.root / "alias").symlink_to(self.root / ".meta", target_is_directory=True)
        self.check(1, "Unsupported source entry: 'alias'")

    def test_git_checkout(self):
        (self.root / ".git").mkdir()
        self.check(1, "Unsupported source entry: '.git'")


if __name__ == "__main__":
    unittest.main()
