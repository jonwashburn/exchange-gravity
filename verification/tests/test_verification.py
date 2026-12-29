"""Negative controls on the regenerated result and the actual manuscript."""
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

from check_paper import check
from hydrogen import balance
from shell import shell


class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.paper = Path("main.tex").read_text(encoding="utf-8")
        cls.data = json.loads(Path("results.json").read_text())["[Calculated]"]
        check(cls.paper, cls.data)

    def reject(self, before, after):
        changed = self.paper.replace(before, after, 1)
        self.assertNotEqual(self.paper, changed)
        with self.assertRaises(ValueError):
            check(changed, self.data)

    def test_midpoint_sign(self):
        self.reject("-10.25103", "+10.25103")

    def test_rounding(self):
        self.reject("0.09310", "0.0931")

    def test_different_calculation(self):
        changed = json.loads(json.dumps(self.data))
        changed["hydrogen"]["lengths"]["Table VII"]["a_bohr"] += 0.001
        with self.assertRaisesRegex(ValueError, "Table 2 mismatch"):
            check(self.paper, changed)

    def test_direction(self):
        self.reject(r"dR\ge0", r"dR\le0")

    def test_density_exponent(self):
        self.reject(r"4.8\times10^{21}", r"4.8\times10^{22}")

    def test_witness(self):
        self.reject("-4=6k-16", "-4=6k+16")

    def test_shell_weight(self):
        self.reject(r"\exp(-3\pi", r"\exp(+3\pi")

    def test_swap(self):
        lines = self.paper.splitlines()
        i = next(j for j, line in enumerate(lines) if line.strip().startswith("aug-cc-pVDZ &"))
        self.reject("\n".join(lines[i:i+2]), "\n".join(lines[i:i+2][::-1]))

    def test_runaway(self):
        with self.assertRaises(ArithmeticError):
            balance(lambda x: 1e20 * (7 - x), lambda x: 0.)

    def test_turning_point(self):
        with self.assertRaisesRegex(ArithmeticError, "pole"):
            balance(lambda x: .001 * (x - 7), lambda x: 0.)

    def test_shell_domain(self):
        with self.assertRaises(ValueError):
            shell(float("nan"))
        with self.assertRaises(ArithmeticError):
            shell(1.)

    def test_cache_and_optimization(self):
        for flags, target, expected, env in (
                ([], "nested-out", "Choose a new directory", os.environ),
                ([], ".", "FileExistsError", os.environ),
                (["-O"], ".", "Run without", os.environ),
                ([], ".", "Run without", dict(os.environ, PYTHONOPTIMIZE="1"))):
            proc = subprocess.run([sys.executable, *flags, "reproduce.py", "--from-scratch", target],
                                  capture_output=True, text=True, env=env)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn(expected, proc.stderr)


if __name__ == "__main__":
    unittest.main()
