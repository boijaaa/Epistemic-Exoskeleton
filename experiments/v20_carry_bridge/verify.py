"""Check the CarryBridge release. --replay also runs both Python enumerations."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE / "CarryBridge"


def require(test, why):
    if not test:
        raise SystemExit(why)


def verify():
    manifest = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    hashes = {}
    for row in manifest:
        digest, name = row.split("  ", 1)
        hashes[name.removeprefix("./")] = digest
    require(len(manifest) == len(hashes) == 17, "Unexpected manifest.")
    names = set(hashes) | {"SHA256SUMS"}
    with zipfile.ZipFile(HERE / "CarryBridge.zip") as z:
        require(len(z.namelist()) == len(names) and
                set(z.namelist()) == {"CarryBridge/" + n for n in names}, "ZIP file list differs.")
        for name in sorted(names):
            body = (ROOT / name).read_bytes()
            require(body == z.read("CarryBridge/" + name), "ZIP mismatch " + name)
            if name in hashes:
                require(hashlib.sha256(body).hexdigest() == hashes[name], "Digest mismatch " + name)
    print("18 ZIP members match the files. 17 SHA-256 digests verified.")
    source = (ROOT / "CarryBridge.lean").read_text(encoding="utf-8")
    checked = (ROOT / "logs/CarryBridge.log").read_text(encoding="utf-8")
    attempted = (ROOT / "logs/Attempt.log").read_text(encoding="utf-8")
    requested = re.findall(r"^#print axioms (\S+)$", source, re.M)
    seen = re.findall(r"^'([^']+)' depends on axioms: \[(.*)\]$", checked, re.M)
    require(checked.startswith("OK\n") and "error:" not in checked and "sorryAx" not in checked,
            "Unexpected Lean diagnostic.")
    require([n for n,_ in seen] == requested and len(set(requested)) == len(requested) == 73,
            "Unexpected dependency audit.")
    for ns, count in (("CarryBridge", 56), ("CarryMinimum", 17)):
        require(sum(n.startswith("Iut." + ns + ".") for n in requested) == count, ns)
    for name, axioms in seen:
        require(set(axioms.split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}, name)
    require(attempted.count("error:") == attempted.count("error: linarith failed") == 2,
            "Expected the two open attempts in Attempt.log.")
    print("73 saved Lean checks and 2 separate failed attempts matched. Lean was not rerun.")


def replay():
    for script, log in (("residual_enumeration.py", "enum.json"), ("relative_enumeration.py", "rel.json")):
        run = subprocess.run([sys.executable, "-I", "-B", script], cwd=ROOT, check=True,
                             stdout=subprocess.PIPE)
        require(json.loads(run.stdout) == json.loads((ROOT / "logs" / log).read_bytes()),
                "Enumeration differs for " + script)
        print(script + " matched " + log)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    verify()
    if args.replay:
        replay()
