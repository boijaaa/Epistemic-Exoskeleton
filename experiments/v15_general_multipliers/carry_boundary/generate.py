"""Print an answer-only example in conventional most-significant-first order."""
import argparse
import lift
import visible

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('base', type=int)
    p.add_argument('multiplier',type=int)
    args=p.parse_args()
    b,m=args.base,args.multiplier
    if b%2 or not (11<=m<=40 and m<b):
        p.error('Use an even base b and 11 <= m <= 40, m < b.')
    groups,reps=lift.generate(b,m)
    w=lift.make(b,groups,reps)
    y=visible.output(b,m,w)
    check=visible.certify(b,m,w,y,False)
    assert check==sorted(tuple(sorted(g)) for row in groups for g in row)
    def render(z):
        if b<=36:
            return ''.join("0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"[i] for i in reversed(z))
        return ' '.join(str(i) for i in reversed(z))
    print(render(w))
    print(render(y))
    print('length',len(w),'groups',len(check),'old lower',lift.relation(b,m))
if __name__=='__main__':
    main()
