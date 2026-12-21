import re,sys,ast
from collections import Counter
def grids():
 for line in open('fam.txt'):
    if not line.startswith('GRID '): continue
    parts=line.strip().split('] ')
    assert len(parts)==5
    P=ast.literal_eval(parts[0][5:]+']')
    H=[]
    for i,p in enumerate(parts[1:]):
        e,a=p.split(' ',1)
        H.append((int(e),[tuple(map(int,line.split(', '))) for line in (a+']' if i<3 else a)[2:-2].split('], [')]))
    yield P,H

def inds(n):
 while n:
  yield (n&-n).bit_length()-1
  n&=n-1
if __name__=='__main__':
    m=[]
    for t,h in grids():
        m+=list(map(lambda v:len(v[1]),h))
    print(min(m),max(m),sum(m),sum(m)/len(m),Counter((x//100) for x in m))
