"""Verify archived files and replay proofs in an isolated temporary directory."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent


def verify_package(name, manifest):
    src = ROOT / name
    files = {}
    for line in (src / manifest).read_text(encoding="utf-8").splitlines():
        digest, label = line.split(maxsplit=1)
        if Path(label).name != label or label in files:
            raise ValueError(label)
        data = (src / label).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Digest mismatch in {name}/{label}")
        files[label] = data
    files[manifest] = (src / manifest).read_bytes()
    with zipfile.ZipFile(ROOT / (name + ".zip")) as package:
        entries = [item.filename for item in package.infolist() if not item.is_dir()]
        if sorted(entries) != sorted(f"{name}/{p}" for p in files):
            raise ValueError(f"File list mismatch in {name}")
        for path, data in files.items():
            if package.read(f"{name}/{path}") != data:
                raise ValueError(f"Archive mismatch in {name}/{path}")
    print(f"{name} verified {len(files)} files", flush=True)
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Please use Python without -O")
    neti = verify_package("Rule73-Neti", "SHA256SUMS")
    aion = verify_package("Rule73-Aion", "MANIFEST.sha256")
    with tempfile.TemporaryDirectory() as tmp:
        for name, files in [("neti", neti), ("aion", aion)]:
            path = Path(tmp) / name
            path.mkdir()
            for label, data in files.items():
                (path / label).write_bytes(data)
        work = Path(tmp) / "neti"
        for script in ("verify", "check", "proof", "certificate", "fork", "returning"):
            result = subprocess.check_output([sys.executable, "-B", script + ".py"], cwd=work)
            if result.splitlines() != neti[script + ".log"].splitlines():
                raise ValueError("Output mismatch in " + script)
        if (work / "center_fork.csv").read_bytes() != neti["center_fork.csv"]:
            raise ValueError("Different collision history")
        if args.replay:
            subprocess.run(["bash", "verify.sh", "short"], cwd=Path(tmp) / "aion", check=True)
            subprocess.run(["g++", "-O3", "-std=c++17", "direct.cpp", "-o", "direct"], cwd=work, check=True)
            if subprocess.check_output([str(work / "direct")], cwd=work) != neti["direct.log"]:
                raise ValueError("Direct Rule 73 replay differs")
        print("All requested checks passed.")


if __name__ == "__main__":
    main()
