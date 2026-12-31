"""Run from any directory. No Lean process or network is used."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', PYTHONHASHSEED='0')


def run(base, *command):
    subprocess.run(command, cwd=base, env=ENV, check=True)


def matches(base, manifest):
    count = 0
    for record in (base / manifest).read_text(encoding='utf8').splitlines():
        digest, name = record.split(maxsplit=1)
        path = base / name.lstrip('*')
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f'Unexpected SHA-256 for {path}')
        count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true',
                        help='also regenerate numerical results for the three archived runs')
    args = parser.parse_args()
    python = (sys.executable, '-B')
    matches(HERE, 'SHA256SUMS')
    for name, n in [('CurveShift', 72), ('NormGrid', 59), ('PoleLedger', 36)]:
        root = HERE / 'runs' / name
        if matches(root, 'SHA256SUMS') != n:
            raise SystemExit(f'Unexpected number of files in {name}')
        run(root, *python, 'verify.py', *(['--replay'] if args.replay else []))
    for trial in ('split', 'valuation'):
        run(HERE, *python, f'{trial}/{trial}.py', '--check')
    output = subprocess.check_output(['node', 'paired/probe.js'], text=True, cwd=HERE)
    counts = re.findall(r'(\w+):\s*(\d+)', output)
    if counts != list(zip(['same', 'separated', 'columns', 'recovered', 'control'],
                          ['64', '64', '744', '744', '744'])):
        raise SystemExit('Unexpected counts: ' + output)
    print(output.strip())
    print('v0.17 OK. Lean compilation is a separate step.')


if __name__ == '__main__':
    main()
