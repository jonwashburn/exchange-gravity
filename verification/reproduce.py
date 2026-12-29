"""Rebuild all reported numerical results in a new directory."""
import argparse
from importlib.metadata import version
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SOURCES = ("calculate.py", "hydrogen.py", "shell.py", "check_paper.py",
           "requirements.txt", "tests/test_verification.py", "reproduce.py")


def prepare(target):
    target = target.expanduser()
    if target.exists() or target.is_symlink():
        raise FileExistsError(f"Output path must be new: {target}")
    target = target.resolve()
    root = HERE.parent
    if target.is_relative_to(root):
        raise ValueError("Choose a new directory outside the repository")
    target.mkdir(mode=0o700)
    for source in SOURCES:
        path = HERE / source
        dest = target / source
        dest.parent.mkdir(exist_ok=True)
        shutil.copyfile(path, dest)
    shutil.copyfile(root / "paper" / "main.tex", target / "main.tex")
    return target


def main():
    if sys.flags.optimize or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Run without -O, -OO or PYTHONOPTIMIZE")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--from-scratch", type=Path, required=True, metavar="NEW_DIRECTORY")
    args = parser.parse_args()
    if sys.version_info[:2] != (3, 10):
        raise SystemExit("Use Python 3.10 with requirements.txt")
    out = prepare(args.from_scratch)
    env = dict(PATH=os.defpath, HOME=str(out), TMPDIR=str(out), PYSCF_TMPDIR=str(out),
               PYTHONHASHSEED="129", PYTHONDONTWRITEBYTECODE="1", PYTHONNOUSERSITE="1",
               OMP_DYNAMIC="FALSE", MKL_DYNAMIC="FALSE")
    for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
                "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS",
                "GOTO_NUM_THREADS", "OMP_THREAD_LIMIT"):
        env[key] = "1"

    def run(*args):
        subprocess.run([sys.executable, "-B", "-s", *args], env=env, cwd=out, check=True)

    run("-c", "from reproduce import verify_versions; verify_versions()")
    run("calculate.py")
    run("check_paper.py", "main.tex", "results.json")
    run("-m", "unittest", "discover", "-f", "-s", "tests")
    print(f"[Calculated] Reproduction succeeded in {out}")


def verify_versions():
    for line in (HERE / "requirements.txt").read_text().splitlines():
        name, required = line.split("==")
        if version(name) != required:
            raise RuntimeError(f"Need {line}, found {version(name)}")


if __name__ == "__main__":
    main()
