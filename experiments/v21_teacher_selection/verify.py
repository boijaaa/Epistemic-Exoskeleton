"""Run from a checkout. --replay recomputes scores and selected training runs in a temporary copy."""
import argparse
import csv
import hashlib
from pathlib import Path, PurePosixPath
import statistics
import subprocess
import sys
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
NAMES = ['Turntaking', 'AutoTeacher', 'TeachingGain']


def checksum(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def manifest(p):
    result = {}
    for line in p.read_text(encoding='utf8').splitlines():
        sha, name = line.split('  ', 1)
        assert len(sha) == 64 and name not in result
        result[name] = sha
    return result


def unpack(dest):
    zips = manifest(ROOT / 'SHA256SUMS.txt')
    assert len(zips) == 5
    for name, digest in zips.items():
        assert Path(name).name == name and checksum(ROOT / name) == digest
    for name in zips:
        with ZipFile(ROOT / name) as z:
            for member in z.namelist():
                rel = PurePosixPath(member)
                assert not rel.is_absolute() and '..' not in rel.parts and rel.parts[0] in NAMES
                assert chr(92) not in member and ':' not in member and not (dest / member).exists()
                z.extract(member, dest)
    for name in NAMES:
        d = dest / name
        hashes = manifest(d / 'SHA256SUMS.txt')
        assert set(hashes) == {p.relative_to(d).as_posix() for p in d.rglob('*') if p.is_file()} - {'SHA256SUMS.txt'}
        for path in hashes:
            assert hashes[path] == checksum(d / path), path
        for path in list(hashes) + ['SHA256SUMS.txt']:
            if not path.endswith('.npz'):
                assert (ROOT / name / path).read_bytes() == (d / path).read_bytes(), path
        print(name, len(hashes)+1, 'files matched.')


def read(p):
    with p.open(encoding='utf8', newline='') as f:
        return list(csv.DictReader(f))


def check_results(dest):
    first = read(dest / 'Turntaking/results/diff.csv')
    rows = [r for r in first if (r['config'],r['layout'],r['test'],r['arm'],r['control']) ==
            ('main','EE','near','alt','fixed')]
    values = {r['score']:round(float(r['delta']),2) for r in rows}
    assert (values['H'], values['A']) == (-.14,.85)
    assert all(int(r['both_gain_seeds']) == 0 for r in rows)
    hist = [r for r in read(dest / 'AutoTeacher/scores/role_history.csv')
            if r['split']=='strict' and r['mode']=='probe']
    assert sum(int(r['H']) for r in hist) == 570
    assert max(int(r['update'])+1 for r in hist if int(r['H'])) == 99
    assert round(100*sum(int(r['A']) for r in hist)/(64*len(hist)),2)==99.42
    third = dest / 'TeachingGain/results'
    effects = [r for r in read(third / 'impact.csv') if r['method']=='gain']
    for t, sd in [('H',1.76), ('A',.61)]:
        values = [int(r['validation_delta']) for r in effects if r['teacher']==t]
        assert len(values)==15360 and round(statistics.pstdev(values),2)==sd
    low = [r for r in effects if r['teacher']=='H' and int(r['own_full'])<int(r['peer_full'])]
    assert len(low)==7508
    counts = [[sum((int(r['audit_delta'])>0)==pos and int(r['selected'])==chosen
                   for r in low) for chosen in (1,0)] for pos in (True,False)]
    assert counts == [[1297,1582],[2080,2549]]
    roles = {r['method']: float(r['H_pct']) for r in read(third / 'assignment.csv')}
    assert (round(roles['old'],2),round(roles['gain'],2))==(.07,43.33)
    values = {r['method']:[round(float(r[x]),2) for x in ['H','A','joint']]
              for r in read(third / 'means.csv') if r['mode']=='active' and r['task']=='ordinary'}
    assert values['old']==[8.45,56.59,7.56] and values['gain']==[7.46,54.91,6.46]
    assert values['oldBatch']==[8.50,56.57,7.48] and values['alt']==[8.15,55.07,6.99]
    print('Main comparisons matched.')


def replay(dest):
    commands = [
        ('Turntaking','verify.py'),('Turntaking','audit.py'),
        ('AutoTeacher','verify_scores.py'),('AutoTeacher','validation.py','--near'),
        ('TeachingGain','verify.py'),('TeachingGain','independent_check.py')
    ]
    for name,*args in commands:
        subprocess.run([sys.executable,'-B',*args],cwd=dest/name,check=True)


if __name__=='__main__':
    if not __debug__:
        sys.exit('Run without -O.')
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--replay', action='store_true')
    args=cli.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        dest=Path(tmp)
        unpack(dest)
        check_results(dest)
        if args.replay:replay(dest)
    print('v0.21 OK')
