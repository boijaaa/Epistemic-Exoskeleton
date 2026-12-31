"""Verify ThetaVolume's published snapshot. Use --replay for the Python checks."""
import argparse
import hashlib
import sys
import subprocess
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE / "ThetaVolume"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def verify():
    files = {p.relative_to(ROOT).as_posix(): p for p in ROOT.rglob("*") if p.is_file()}
    lines = files["SHA256SUMS"].read_text(encoding="utf-8").splitlines()
    digests = {name: sha for sha, name in (line.split("  ", 1) for line in lines)}
    require(len(lines) == len(digests) and set(digests) == set(files) - {"SHA256SUMS"},
            "Digest manifest differs from files.")
    with zipfile.ZipFile(HERE / "ThetaVolume.zip") as z:
        names = z.namelist()
        require(len(names) == len(files) and set(names) == {"ThetaVolume/" + n for n in files},
                "ZIP file list differs from snapshot.")
        for name, path in files.items():
            data = path.read_bytes()
            require(z.read("ThetaVolume/" + name) == data, "ZIP mismatch: " + name)
            if name in digests:
                require(hashlib.sha256(data).hexdigest() == digests[name], "Hash mismatch: " + name)
    print(f"ZIP matches {len(files)} files. Verified {len(digests)} SHA-256 digests.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="Run all four Python checks")
    args = parser.parse_args()
    verify()
    flags = [] if args.replay else ["--logs-only"]
    subprocess.run([sys.executable, "-B", "-X", "utf8", "audit.py", *flags], cwd=ROOT, check=True)
