"""Check the early intervention results by literal strings, shrinking light cones."""
import csv
from hm7 import step,U
from prove import seedrows
from pathlib import Path
def verify():
    data=Path('snapshots.bin').read_bytes()
    cut=8*(1253430//64+1)
    R=740
    a,b=[f'{int.from_bytes(data_section,"little"):b}'[::-1][x-R:x+R+1]for data_section,x in zip([data[:cut],data[cut:]],[716233,716429])]
    def exchange(x,y,n):return x[:R+1-n]+y[R+1-n:R+1]+x[R+1:]
    rows=[a,b]+[exchange(x,y,n) for n in (1,5)for x,y in ((a,b),(b,a))]
    with open('windows.csv') as f,open('growth.csv') as g:
        reader=csv.reader(f);next(reader)
        stats=csv.reader(g);next(stats)
        for h in range(344):
            record=next(reader); n=R-h+4*(h//7)+U[h%7]
            assert [w[n:n+7]for w in rows]==record[1:7]
            sizes=[sum(a!=b for a,b in zip(rows[i][R-2*h:R+1],rows[j][R-2*h:R+1]))for i,j in [(0,2),(1,3),(0,1)]]
            assert [h]+sizes==list(map(int,next(stats)))
            rows=list(map(step,rows))
    print('Direct string cross-check through step 343 OK.')
if __name__=='__main__':verify()
