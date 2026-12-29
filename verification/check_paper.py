"""Match the manuscript tables to fresh numerical results at printed precision."""
import argparse
import difflib
import json
from math import isqrt
import os
from pathlib import Path
import re
import sys

TABLE = re.compile(r"\\begin\{tabular\}.*?\\end\{tabular\}", re.S)
NAMES = ("aug-cc-pVDZ", "aug-cc-pVTZ", "aug-cc-pVQZ", "Table VII", "Prior value")


def render_tables(data):
    shell = [r"\begin{tabular}{rrrr}", r"\hline",
             r"$\epsilon$ & $W(1)$ & $\mu(2)$ & $W(1)/\sqrt{1-\mu(2)/2}$ \\", r"\hline"]
    for e, w, mu, ratio in data["shell"]:
        if not (0 < w < ratio < 1 and 0 < mu < 2):
            raise ValueError("Shell outside the reported regime")
        shell.append(f"{e:.2f} & {w:.8f} & {mu:.8f} & {ratio:.8f}" + r" \\")
    hydrogen = data["hydrogen"]
    lengths = hydrogen["lengths"]
    pair = [r"\begin{tabular}{lrrr}", r"\hline",
            r"Input & $a/a_0$ & $a$ (nm) & $p$ ($10^{-8}$ Pa) \\", r"\hline"]
    for name in NAMES:
        row = lengths[name]
        pair.append(f"{name} & {row['a_bohr']:.4f} & {row['a_nm']:.5f} & "
                    f"{row['pressure_Pa']*1e8:.2f}" + r" \\")
    parts = [r"\begin{tabular}{lrr}", r"\hline",
             r"Term & Length ($a_0$) & Pressure ($10^{-7}$ Pa) \\", r"\hline"]
    tab = lengths["Table VII"]
    for name, a in zip(("Relative motion", "Midpoint", "Half-gap", "Total"),
                       tab["terms_bohr"] + [tab["a_bohr"]], strict=True):
        p = a * hydrogen["Pa_per_bohr"] * 1e7
        parts.append("{} & ${:+.5f}$ & ${:+.5f}$".format(name, a, p) + r" \\")
    return ["\n".join(lines + [r"\hline", r"\end{tabular}"])
            for lines in (shell, pair, parts)]


def check(source, data):
    source = re.sub(r"(?<!\\)%[^\n]*", "", source)
    floats = re.findall(r"\\begin\{table\}.*?\\end\{table\}", source, re.S)
    if len(floats) != 3 or any("[Calculated]" not in block for block in floats):
        raise ValueError("Each numerical table needs its provenance label")
    tables = TABLE.findall(source)
    if len(tables) != 3:
        raise ValueError("Expected exactly three numerical tables")
    for index, (actual, expected) in enumerate(zip(tables, render_tables(data)), 1):
        a = [line.strip() for line in actual.splitlines()]
        b = [line.strip() for line in expected.splitlines()]
        if a != b:
            diff = "\n".join(difflib.unified_diff(b, a, "computed", "paper", lineterm=""))
            raise ValueError(f"Table {index} mismatch\n{diff}")
    outside_tables(TABLE.sub("", source), data)


def outside_tables(text, data):
    from hydrogen import density, unit

    body = text.split(r"\begin{document}")[-1].split(r"\begin{thebibliography}")[0]
    compact = re.sub(r"\s+", "", body)
    number, exponent = format(density, ".1e").split("e")
    field = "n=" + number + r"\times10^{" + str(int(exponent)) + r"}\,\mathrm{m}^{-3}"
    if compact.count(field) != 1 or float(format(density, ".1e")) != density:
        raise ValueError("Density, units or precision differ from the model input")
    if re.search(r"\d+\.\d+", compact.replace(field, "")):
        raise ValueError("Unregistered decimal outside a table")

    # Exact arithmetic for the null addition witness, in its time-space plane.
    x, y, shift = 1, 3, 12
    norm2 = [(t + shift)**2 - shift**2 for t in (x, y)]
    r, s = map(isqrt, norm2)
    dot = (x + shift) * (y + shift) - shift**2
    initial, decrement = -(y - x)**2, (s - r)**2
    factor = dot - r*s
    k, remainder = divmod(initial + decrement, factor)
    if [r*r, s*s] != norm2 or remainder or k != 2:
        raise ArithmeticError("Invalid null addition witness")
    expressions = (
        f"({x},0,0)$and$({y},0,0)$andadd$({shift},{shift},0)",
        f"radii are ${r}$ and ${s}$".replace(" ", ""),
        f"innerproductis${dot}$",
        f"${initial}={factor}k-{decrement}$",
        f"$k={k}$",
        r"$a=1$,$R=2$",
        r"$\psi=\epsilon\sin^2(\pi(r-1))$",
        r"$W(1)=\exp(-3\pi^2\epsilon^2/4)$",
    )
    for expr in expressions:
        if expr not in compact:
            raise ValueError(f"Numerical example changed: {expr}")

    # Guard the directions of the mathematical hypotheses and conclusions.
    # The numerical checks below evaluate the reported examples only.
    inequalities = (r"P_{\lambda\lambda}\ge|h'|^2/s^2", "1+J=d>1", "O>0",
                    r"F=-4\alpha/O>0", r"V_t-V_s\\geB(f)-B(|f|)",
                    r"\right)\ge0", r"X\ge0", r"dR\ge0", r"\mathcalU>0",
                    r"y=|h|^2>0", r"1-\lambday>0")
    for expr in inequalities:
        if expr not in compact:
            raise ValueError(f"Inequality changed: {expr}")
    h = data["hydrogen"]
    rows = h["lengths"]
    values = [rows[n]["pressure_Pa"] for n in NAMES]
    if not (all(rows[n]["a_bohr"]*unit == rows[n]["pressure_Pa"] for n in NAMES)
            and values[0] > values[1] > values[2] > values[3] > values[4] > 0
            and rows["Table VII"]["terms_bohr"][2]*unit > values[3]
            and rows["Table VII"]["derivative_bohr"]*unit > values[3]):
        raise ValueError("Pressure sign, comparison or response failed")


if __name__ == "__main__":
    if sys.flags.optimize or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Optimized Python is unsupported")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", type=Path)
    parser.add_argument("results", type=Path)
    args = parser.parse_args()
    data = json.loads(args.results.read_text(encoding="utf-8"))["[Calculated]"]
    check(args.paper.read_text(encoding="utf-8"), data)
    print("[Calculated] Manuscript matches regenerated values")
