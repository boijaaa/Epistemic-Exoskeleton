"""Default checks of stored files. --full retrains and compares all records."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile
import shutil

HERE=Path(__file__).resolve().parent

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--full',action='store_true')
    args=p.parse_args()
    original=HERE/'results'
    with tempfile.TemporaryDirectory() as folder:
        out=Path(folder)
        if args.full:
            scripts=['experiment.py','exhaustive.py','evaluate.py','extra.py','audit.py']
        else:
            shutil.copytree(original,out,dirs_exist_ok=True)
            scripts=['audit.py']
        for script in scripts:
            print("Running",script,flush=True)
            subprocess.run([sys.executable,str(HERE/script),'--out',str(out)],
                           check=True,stdout=subprocess.DEVNULL)
        names=sorted(i.name for i in original.iterdir() if i.is_file())
        if names!=sorted(i.name for i in out.iterdir() if i.is_file()):
            raise ValueError("Result set mismatch")
        if not args.full:
            names=['audit.json','lineage.csv']
        for fname in names:
            if (out/fname).read_text(encoding='utf8')!=(original/fname).read_text(encoding='utf8'):
                raise ValueError(fname)
        print('Verified',len(names),'recreated files.')
if __name__=='__main__':
    main()
