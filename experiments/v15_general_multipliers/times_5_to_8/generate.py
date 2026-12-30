"""Display one shortest input and answer in conventional, most-significant-first order."""
import argparse
from recipe import example, output, length

def display(w,b):
    if b<=36:
        return ''.join('0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ'[p] for p in reversed(w))
    return ' '.join(map(str,reversed(w)))

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('base',type=int)
    parser.add_argument('multiplier',type=int,choices=range(5,9))
    parser.add_argument('--old',action='store_true',help='use previous base-11 partition with the new Plan')
    a=parser.parse_args()
    b,m=a.base,a.multiplier
    if b<=m:
        parser.error('base must exceed the multiplier')
    if a.old and b!=11:
        parser.error('--old requires base 11')
    w=example(b,m,a.old)
    assert len(w)==length(b,m)
    print('base',b,'multiplier',m,'length',len(w))
    print('input ',display(w,b))
    print('output',display(output(b,m,w),b))

if __name__=='__main__':
    main()
