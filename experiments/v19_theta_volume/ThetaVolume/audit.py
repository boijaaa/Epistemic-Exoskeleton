"""Check archived Lean diagnostics, with optional replay of the Python examples."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(value, msg):
    if not value:
        raise SystemExit(msg)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def verify_module(file, stem, count):
    source = read(file + ".lean")
    log = read("logs/" + stem + ".log")
    require(read("logs/" + stem + ".status").strip() == "0", file)
    require(not any(x in log for x in ("error:", "warning:", "sorryAx", "failed")), file)
    require(not re.search(r'\b(?:sorry|admit|native_decide|sorryAx|unsafe|partial)\b|^\s*axiom\s',
                          source, re.M), file)
    requested = re.findall(r"^#print axioms (\S+)", source, re.M)
    printed = re.findall(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)$",
                         log, re.M)
    require(len(requested) == count == len(printed), file)
    for key, (name, axioms) in zip(requested, printed):
        require(name == key or name.endswith("." + key), name)
        if file == "Numeral":
            require(not axioms, name)
        else:
            require(axioms and set(axioms.split(", ")) <= ALLOWED, name)
    print(file, "passed,", count, "saved axiom reports")
    return [n for n, _ in printed]


def verify_attempt(module, tail, folder):
    log = read(folder + "Attempt.log")
    lines = (read(module + ".lean") + read(tail)).splitlines()
    errors = re.findall(r"Trial.lean:(\d+):\d+: error: linarith failed to find a contradiction", log)
    require(log.count("error:") == len(errors) == 2 and "sorryAx" not in log and
            "warning:" not in log, module)
    for n in errors:
        require("linarith only" in lines[int(n)-1], module)
    for line in read(folder + "standalone.log").splitlines():
        require(line in log, line)
    print(module, "two open attempts confirmed, separate from compiled modules")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs-only", action="store_true")
    args = parser.parse_args()
    all_names = []
    for values in [("ThetaVolume", "volume/standalone", 37), ("ThetaFinal", "standalone", 44),
                   ("Numeral", "numeral", 2), ("Prime", "prime", 2), ("Endgame", "endgame", 6)]:
        all_names.extend(verify_module(*values))
    require(len(set(all_names)) == 91, "Report total mismatch")
    verify_attempt("ThetaVolume", "Open.tail", "logs/volume/")
    verify_attempt("ThetaFinal", "Final.tail", "logs/")
    if not args.logs_only:
        for name in ("Family", "Example", "Legendre", "Example17"):
            out = subprocess.check_output([sys.executable, "-B", "-X", "utf8", name+".py"],
                                          cwd=ROOT, encoding="utf-8")
            require(out == read(name+".out"), name+" differs")
            print(name, "reproduced")


if __name__ == "__main__":
    main()
