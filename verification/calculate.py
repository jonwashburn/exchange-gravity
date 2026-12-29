"""Generate full-precision results without a cache."""
import json
import os
import random
import sys

if sys.flags.optimize or os.environ.get("PYTHONOPTIMIZE"):
    raise SystemExit("Optimized Python is unsupported")

import numpy as np
from hydrogen import hydrogen
from shell import shells

if __name__ == "__main__":
    random.seed(129)
    np.random.seed(129)
    data = {"[Calculated]": {"shell": shells(), "hydrogen": hydrogen()}}
    with open("results.json", "x", encoding="utf-8") as out:
        json.dump(data, out, allow_nan=False, separators=(",", ":"))
