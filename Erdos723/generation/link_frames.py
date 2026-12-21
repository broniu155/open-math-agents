"""Match normalized side pairs and singleton labels to concrete packed frames."""
import ast, json, re
from pathlib import Path
from itertools import chain
root=Path(__file__).resolve().parent
def read(file):
    return (root/file).read_text(encoding='utf8')
orbit=json.loads(read('orbit/data.json'))
base=json.loads(read('support/base.json'))
tri=list(map(set,base['triples']+base['pasch']))
refs=int(re.search(r'def ref .*?\n  \((0x[0-9A-F]+)',read('MatchData.lean'))[1],16)
def order(i,s):
    return [tri[(refs>>(8*(20*i+10*s+j)))&255] for j in range(10)]
def indices(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def pack(seq,w):
    return sum(x<<(w*j) for j,x in enumerate(seq))
def extract():
    per=[[] for _ in range(42)]
    ids={v['index']:i for i,v in enumerate(orbit['original'])}
    desc={}
    for path in sorted((root/'grid').glob('Batch??.lean')):
        for num,idx,ordno,word in re.findall(r'def g(\d+) : Frame := ⟨(\d+), (\d+), (0x[0-9A-F]+),',path.read_text(encoding='utf8')):
            i=ids[int(idx)]
            move=orbit['original'][i]['move']
            rows=[(int(word,16)>>(30*r))&((1<<30)-1) for r in range(111)]
            support=[{move[p] for p in indices(r) if p<19} for r in rows]
            u=[move.index(j) for j in range(19)]
            slots=[[support.index(v) for v in order(i,s)] for s in range(2)]
            pref=[r&((1<<19)-1) for r in rows[:43]]
            code=(pack(u,5),pack(chain(*slots),6),pack(pref,19))
            assert desc.setdefault(i,code)==code
            def side(s):
                pairs=[]
                for q in range(19+5*s,24+5*s):
                    pair=[j for j,r in enumerate(slots[s]) if rows[r]>>q&1]
                    assert len(pair)==2
                    pairs.append((*pair,q))
                return sorted(pairs)
            a,b=side(0),side(1)
            point=[q for _,_,q in a+b]+[29]
            assignment=[]
            for _,_,x in a:
                for _,_,y in b:
                    r,=[k for k,v in enumerate(rows) if v>>x&1 and v>>y&1]
                    assignment.append(next(iter(support[r])) if r>=43 else 0)
            key=([j for _,j,_ in a],[j for _,j,_ in b],assignment)
            per[i].append((key,int(num),pack(point,5),path.stem,int(word,16)))
    assert sum(map(len,per))==1087
    return desc,per
if __name__=='__main__':
    d,p=extract()
    print(len(d),[len(x) for x in p])
    print(p[0][0][:4])
