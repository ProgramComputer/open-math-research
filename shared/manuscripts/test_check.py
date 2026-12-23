"""Run offline regression tests for the manuscript review checker."""

from pathlib import Path
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
import unittest


class ManuscriptChecks(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.checker = self.root / "shared/manuscripts/check.py"
        self.checker.parent.mkdir(parents=True)
        shutil.copyfile(Path(__file__).with_name("check.py"), self.checker)
        self.folder = self.root / "topics/example"
        self.folder.mkdir(parents=True)
        # Two records ensure that silently skipping a missing root cannot
        # masquerade as a successful run over a nonempty set of papers.
        for name in ("paper", "companion"):
            self.make_paper(name)

    def make_paper(self, name):
        def put(file, content):
            data = content.encode()
            (self.folder / file).write_bytes(data)
            return hashlib.sha256(data).hexdigest()

        page = name + ".md"
        links = f"[Paper]({name}.pdf#page=2) · [Source]({name}.tex)"
        data = {
            "landing": [page],
            "records": {page: put(page, links)},
            "required": ["Theorem"],
            "excluded": ["superseded"],
            "files": {
                name + ".tex": put(name + ".tex", r"\input{lemma}"),
                "lemma.tex": put("lemma.tex", "Theorem"),
                name + ".pdf": put(name + ".pdf", "test fixture"),
            },
        }
        (self.folder / (name + ".review.json")).write_text(json.dumps(data))

    def invoke(self, *args):
        return subprocess.run([sys.executable, "-B", self.checker, *args], cwd=self.root,
                              text=True, capture_output=True)

    def rejects(self, reason, *args):
        run = self.invoke(*args)
        self.assertNotEqual(run.returncode, 0)
        self.assertIn(reason, run.stderr)

    def test_discovery(self):
        run = self.invoke()
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(run.stdout.count("PASS "), 2)

    def test_missing_root(self):
        (self.folder / "paper.tex").unlink()
        self.rejects("missing or nonlocal input")

    def test_missing_input(self):
        (self.folder / "lemma.tex").unlink()
        self.rejects("missing or nonlocal input")

    def test_transitive_input(self):
        (self.folder / "lemma.tex").write_text(r"Theorem\input{detail}")
        (self.folder / "detail.tex").write_text("new dependency")
        self.rejects("changes since layout")

    def test_stale_scope(self):
        (self.folder / "lemma.tex").write_text("Theorem superseded")
        self.rejects("obsolete text")

    def test_pdf_mismatch(self):
        (self.folder / "paper.pdf").write_bytes(b"changed")
        self.rejects("changes since layout")

    def test_landing_mismatch(self):
        (self.folder / "paper.md").write_text("new attribution")
        self.rejects("Recheck attribution")

    def test_explicit_write_only(self):
        self.rejects("explicit TeX", "--write")
        self.assertEqual((self.folder / "paper.pdf").read_text(), "test fixture")


if __name__ == "__main__":
    unittest.main()
