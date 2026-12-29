"""Recalculate the scale note in a new directory. Standard library only."""
import argparse
from decimal import Decimal
from pathlib import Path
import re
import shutil
import subprocess
import sys


def tex(value, digits):
    coefficient, exponent = format(Decimal(value), f".{digits}E").split("E")
    return coefficient + r"\times10^{" + str(int(exponent)) + "}"


def verify(note, output):
    rows = re.findall(r"^n=(\S+) x=(\S+) apparent_Z=(\S+) apparent_G=(\S+)$",
                      output, re.M)
    if len(rows) != 9:
        raise ValueError("Expected nine density calculations")
    table = [line for line in note.splitlines() if line.startswith("| $")]
    expected = ["| " + " | ".join("$" + tex(x, 5) + "$" for x in row) + " |"
                for row in rows[:3]]
    if table != expected:
        raise ValueError("Density table differs at printed precision")
    contrast, threshold = re.findall(r"contrast=(\S+), per-row threshold=(\S+)", output)[0]
    tail = [line.split("=")[-1].split()[0] for line in output.splitlines()[-4:]]
    for x, digits in [(contrast, 5), (threshold, 5)] + [(v, 2) for v in tail]:
        if "$" + tex(x, digits) + "$" not in note:
            raise ValueError("Missing printed result " + x)
    if r"e<b\sqrt{na^3}/8" not in note:
        raise ValueError("Error margin has changed")


def main():
    if sys.flags.optimize:
        raise SystemExit("Run without optimization")
    parser = argparse.ArgumentParser()
    parser.add_argument("--from-scratch", required=True, type=Path)
    target = parser.parse_args().from_scratch.resolve()
    here = Path(__file__).resolve().parent
    if target.is_relative_to(here.parent):
        raise SystemExit("Choose a new directory outside the repository")
    target.mkdir(parents=True, exist_ok=False)
    for source in [here / "README.md", here.parent / "verification" / "gas_scale.py"]:
        shutil.copyfile(source, target / source.name)
    result = subprocess.run([sys.executable, "-I", "gas_scale.py"], cwd=target,
                            check=True, capture_output=True, text=True).stdout
    (target / "example.txt").write_text(result, encoding="utf-8")
    if result != (here / "example.txt").read_text(encoding="utf-8"):
        raise SystemExit("Example output differs")
    note = (target / "README.md").read_text(encoding="utf-8")
    verify(note, result)
    rows = [s for s in note.splitlines() if s.startswith("| $")]
    for bad in [note.replace(rows[0], rows[1]),
                note.replace(rows[1], rows[1].replace("$", "$-", 1)),
                note.replace(r"e<b\sqrt", r"e>b\sqrt")]:
        try:
            verify(bad, result)
        except ValueError:
            continue
        raise SystemExit("A corrupted example passed")
    print("[Calculated] Output, table, sensitivity figures and three negative controls passed.")


if __name__ == "__main__":
    main()
