"""Export the anonymous cases and evaluation targets for other learners. Use target fields after prediction."""
import csv,gzip,io
from world import ROOT,sequence
def main():
    with gzip.GzipFile(str(ROOT/'data'/'stream.csv.gz'),mode='wb',mtime=0) as raw,io.TextIOWrapper(raw,encoding='utf8',newline='') as t:
        c=csv.writer(t,lineterminator='\n')
        c.writerow(['rep','round','row']+['x%02d'%i for i in range(24)]+['failed','delta','n','target_delta','target_n'])
        for rep in range(24):
            for turn,batch in enumerate(sequence(rep),1):
                for i,(x,y,truth) in enumerate(batch):c.writerow([rep,turn,i,*x,y,*truth])
if __name__=='__main__':main()
