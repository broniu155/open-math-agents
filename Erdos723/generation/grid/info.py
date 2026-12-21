import re,sys,ast
def grids():
 for line in open('grids.txt'):
    if not line.startswith('GRID '): continue
    vals=re.findall(r'\[[^\]]+\]|\d+',line)
    yield ast.literal_eval(vals[0]), [(int(e),list(map(int,c[1:-1].split(',')))) for e,c in zip(vals[1::2],vals[2::2])]
def inds(n):
 while n:
  yield (n&-n).bit_length()-1
  n&=n-1
def profile(t,h,e,c):
  uses=[sum(1<<i for i,d in enumerate(c) if (d>>j)&1) for j in range(111)]
  compat=[(1<<len(c))-1 for _ in c]
  for i,d in enumerate(c):
    for j in inds(d): compat[i]&=~uses[j]
  pivots=[ [uses[j] for j in inds(e) if t[j]>>i&1] for i in range(30) if not(t[h]>>i&1) ]
  assert all(len(p)==6 for p in pivots)
  pc=[sum(compat[i].bit_count() for i in inds(u)) for u in uses if u]
  pairs=min((sum((u & compat[i]).bit_count() for i in inds(v)),v,u) for p in pivots for v in p for u in p if u!=v)
  n,m,o=pairs
  triples=min((sum((x & compat[i] & compat[j]).bit_count() for i in inds(m) for j in inds(o & compat[i])),x) for p in pivots if m in p and o in p for x in p if x!=m and x!=o)
  pools=next(p for p in pivots if m in p and o in p)
  print(h,len(c),sum(u.bit_count() for u in compat)/len(c),min(u.bit_count() for u in uses if u),max(u.bit_count() for u in uses if u),n,triples[0],sorted(u.bit_count() for u in pools))
if __name__=='__main__':
  sizes=[]
  for k,(t,z) in enumerate(grids()):
    for h,(e,c) in enumerate(z):
      if k<6: profile(t,h,e,c)
      sizes.append(len(c))
  print(sum(sizes),min(sizes),max(sizes),sum(sizes)/len(sizes))
