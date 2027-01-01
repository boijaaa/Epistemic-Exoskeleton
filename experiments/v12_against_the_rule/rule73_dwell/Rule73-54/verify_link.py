from pathlib import Path
import numpy as np
import csv
def check_old():
    with np.load('audit.npz')as d:
        v=d['old_votes']
        truth=np.unpackbits(d['y'])[343:823543]
        for b in (0,1):
            with open('errors343_'+str(b)+'.csv') as f:reported=[tuple(map(int,row)) for row in list(csv.reader(f))[1:]]
            assert reported==[(int(m),7*int(m)+3,int(v[m,b]%1024),int(truth[m]),int(v[m,b]>>10)) for m in np.flatnonzero(v[:,b]%1024)]
        print("Confirmed both earlier CSVs, including trajectories with correct endpoint.")
if __name__=='__main__':check_old()
