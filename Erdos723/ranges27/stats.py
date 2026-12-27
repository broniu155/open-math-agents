from pathlib import Path
import re
def hexes(file):return [int(x,16) for x in re.findall(r'0x[\da-fA-F]+',Path(file).read_text(encoding='utf8'))]
M,R=hexes('orbit/Tables.lean')[1:3]
coords=hexes('BridgeData.lean')
def candidate(i):return tuple((t>>(5*i))&31 for t in coords)
def support(r,m):
    return sorted([(0,17,18),(9,11,13),(9,12,15),(10,11,15),(10,12,13)]+[candidate(M>>((m*168+i)*8)&255) for i in range(168) if R>>(168*r+i)&1])
def score(X):return sum(sum(p*p for p in t)**3 for t in X)
s=sorted((min((score(support(r,m)),m) for m in range(16)),r) for r in range(42))
for (v,m),r in s:
    assert sum(score(support(r,t))==v for t in range(16))==1
assert len({v for (v,m),r in s})==42
print(s[14],s[28])
Path('ranges27/min.csv').write_text('orbit,move,score,band\n'+''.join(f'{r},{m},{v},{j//14}\n' for j,((v,m),r) in enumerate(s)),encoding='utf8')
