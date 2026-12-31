"""Verify ThetaShift's published snapshot. Use --replay for the Node.js checks."""
import argparse
import hashlib
import re
import subprocess
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE / "ThetaShift"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def verify():
    files = {p.relative_to(ROOT).as_posix(): p for p in ROOT.rglob("*") if p.is_file()}
    lines = files["SHA256SUMS"].read_text(encoding="utf-8").splitlines()
    digests = {name: sha for sha, name in (line.split("  ", 1) for line in lines)}
    require(len(lines) == len(digests) and set(digests) == set(files) - {"SHA256SUMS"},
            "Digest manifest differs from files.")
    with zipfile.ZipFile(HERE / "ThetaShift.zip") as z:
        names = z.namelist()
        require(len(names) == len(files) and set(names) == {"ThetaShift/" + n for n in files},
                "ZIP file list differs from snapshot.")
        for name, path in files.items():
            data = path.read_bytes()
            require(z.read("ThetaShift/" + name) == data, "ZIP mismatch: " + name)
            if name in digests:
                require(hashlib.sha256(data).hexdigest() == digests[name], "Hash mismatch: " + name)
    print(f"ZIP matches {len(files)} files. Verified {len(digests)} SHA-256 digests.")

    for status in ("base.exit", "standalone.status"):
        require(files["logs/" + status].read_text().strip() == "0", status + " failed.")
    source = files["ThetaShift.lean"].read_text(encoding="utf-8")
    log = files["logs/standalone.log"].read_text(encoding="utf-8")
    requested = re.findall(r"^#print axioms (\S+)$", source, re.M)
    observed = re.findall(r"^'([^']+)' depends on axioms: \[(.*)\]$", log, re.M)
    require(len(requested) == 38 and requested == [n for n, _ in observed],
            "Unexpected Lean dependency report.")
    for name, axioms in observed:
        require(set(axioms.split(", ")) <= {"propext", "Quot.sound", "Classical.choice"},
                "Unexpected axiom for " + name)
    print("Saved Lean log matches 38 checks. Lean was not rerun.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="Recompute the local congruences.")
    args = parser.parse_args()
    verify()
    if args.replay:
        result = subprocess.run(["node", "check.mjs"], cwd=ROOT, check=True, stdout=subprocess.PIPE)
        require(result.stdout == (ROOT / "check.out").read_bytes(), "Replay output differs.")
        print("Node.js replay matches check.out.")


if __name__ == "__main__":
    main()
