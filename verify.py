"""Regenerate SAN-I tables in a temporary directory and compare with the archive."""
import argparse
import csv
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
TIMING = {"median_us", "p90_us", "all_groups_sec", "dp_sec"}


def matches(a, b):
    if a == b:
        return True
    try:
        return math.isclose(float(a), float(b), rel_tol=1e-6, abs_tol=1e-9)
    except ValueError:
        return False


def compare(folder, name):
    with (ROOT / "data" / name).open(newline="") as a, (folder / name).open(newline="") as b:
        ref, new = csv.DictReader(a), csv.DictReader(b)
        if ref.fieldnames != new.fieldnames:
            raise ValueError(f"{name} columns changed")
        count = 0
        for count, (x, y) in enumerate(zip(ref, new, strict=True), 1):
            for key in x:
                if key not in TIMING and not matches(x[key], y[key]):
                    raise ValueError(f"{name} row {count} {key} expected {x[key]}, got {y[key]}")
        if not count:
            raise ValueError(f"{name} has no records")
        print(f"PASS {name} ({count} rows)")


def run(full):
    if not __debug__ or os.getenv("PYTHONOPTIMIZE"):
        raise RuntimeError("Enable assertions before running these checks.")
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        scripts = root / "experiments"
        out = scripts / "results" / "part1"
        out.mkdir(parents=True)
        for file in (ROOT / "experiments").glob("*.py"):
            shutil.copy(file, scripts)
        shutil.copytree(ROOT / "data", root / "data")
        for file in (ROOT / "data").glob("d3*.csv"):
            if file.name != "d3_summary.csv":
                shutil.copy(file, out)
        env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
                   VECLIB_MAXIMUM_THREADS="1", MPLCONFIGDIR=str(root / "mpl"))
        jobs = ["check_completion", "check_revision", "d1_width", "d2_controls", "d3_summary"]
        tables = ["tolerances", "d1_errors", "d1_widths", "d2_controls", "d3_summary"]
        if full:
            jobs.extend(["library_sweep", "adaptive_library"])
            tables.extend(["diffusion", "adaptive"])
        for job in jobs:
            subprocess.run([sys.executable, str(scripts / (job + ".py"))],
                           cwd=root, env=env, check=True)
        for table in tables:
            compare(out, table + ".csv")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--diffusion", action="store_true", help="Include the 252 diffusion budgets")
    run(parser.parse_args().diffusion)
