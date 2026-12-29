"""Verify the four standalone packages, their handoffs and their saved results."""
from pathlib import Path
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parent
STAGES = [
    ("01_proof", "Proof", "check.py"),
    ("02_af", "AF", "verify.py"),
    ("03_stop", "Stop", "verify_stop.py"),
    ("04_relearn", "Relearn", "verify.py"),
]


def main():
    for folder, name, _ in STAGES:
        with zipfile.ZipFile(ROOT / f"Aion-Epistemic-{name}.zip") as archive:
            for item in archive.infolist():
                path = ROOT / folder / item.filename
                if path.read_bytes() != archive.read(item):
                    raise ValueError(f"Archive differs from {path}")
    for path, stages in [
        ("polynomial.txt", (0, 1, 2)),
        ("learn.py", (1, 2)),
        ("results/policies.json", (1, 2)),
        ("output/catalog.csv", (2, 3)),
    ]:
        if len({(ROOT / STAGES[i][0] / path).read_bytes() for i in stages}) != 1:
            raise ValueError(f"Stage handoff differs for {path}")
    for folder, _, check in STAGES:
        subprocess.run([sys.executable, "-B", check], cwd=ROOT / folder, check=True)
    print("OK: four packages, shared inputs and saved results")


if __name__ == "__main__":
    main()
