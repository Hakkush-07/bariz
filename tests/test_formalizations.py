import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from catalogue.formalizations import load_proofs, solution_blocks, verify


class ProofTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.path = self.root / "Bariz/Turkey/MO2025/P1.lean"
        self.path.parent.mkdir(parents=True)
        self.path.write_text(
            "/-!\n[AoPS](https://artofproblemsolving.com/community/c6h12p34)\n"
            "## Restatement\n\nFind all\npositive integers $n$.\n\nProposed by Ada\n\n"
            "## Solution\n\nFirst proof.\n\n## Formalization\n\nAnother argument.\n-/"
        )

    @patch("catalogue.formalizations.subprocess.run")
    def test_unchecked_and_modified_sources_are_hidden(self, run):
        self.assertFalse(load_proofs(self.root))
        verify(self.root)
        self.assertEqual([c.args[0] for c in run.call_args_list],
                         [["lake", "build"], ["lake", "lean", "Check.lean"]])
        proof = load_proofs(self.root)["c6h12p34"]
        self.assertEqual(proof.restatement, "Find all positive integers $n$.\n\nProposed by Ada")
        self.assertEqual(proof.solution, "First proof.")
        self.assertIn("Another argument.", proof.source)
        self.path.write_text(proof.source + "\n-- edited")
        self.assertFalse(load_proofs(self.root))
        run.side_effect = [None, subprocess.CalledProcessError(1, "lake")]
        with self.assertRaises(subprocess.CalledProcessError):
            verify(self.root)
        self.assertFalse(load_proofs(self.root))

    def test_ambiguous_link_rejected_before_build(self):
        self.path.with_name("P2.lean").write_text(self.path.read_text())
        with self.assertRaisesRegex(ValueError, "unique AoPS"):
            verify(self.root)

    def test_public_statement_required_before_build(self):
        source = self.path.read_text()
        for heading in ("", "## Restatement\n\n"):
            with self.subTest(heading=heading):
                self.path.write_text(source.partition("## Restatement")[0] + heading +
                                     "## Solution\n\nProof.\n-/")
                with self.assertRaisesRegex(ValueError, "reviewed problem statement"):
                    verify(self.root)

    def test_typeset_prose_escapes_html_and_preserves_tex(self):
        blocks = list(solution_blocks("**Claim.** $a<b$\nby *symmetry*. <script>"))
        self.assertEqual(len(blocks), 1)
        self.assertEqual(blocks[0][1],
                         "<strong>Claim.</strong> $a&lt;b$ by <em>symmetry</em>. &lt;script&gt;")
