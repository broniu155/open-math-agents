"""Generate exact-cover replay records from the saved mathematical data."""
from pathlib import Path
from family_cert import load, pack, root
import hashlib, struct, sys, time, os
def fields(sys):
    return [len(sys.hits),sys.n,(sys.pitch-1)//len(sys.hits),
            pack(sys.hits,sys.pitch),pack([x&((1<<70)-1) for x in sys.hints],70)]

def encode(values):
    out=bytearray()
    for n in values:
        size=(n.bit_length()+63)//64
        out.extend(struct.pack('<I',size))
        out.extend(n.to_bytes(size*8,'little'))
    return out

def read(path):
    with path.open('rb') as f:
        for _ in range(4):
            vals=[]
            for _ in range(15):
                size=struct.unpack('<I',f.read(4))[0]*8
                b=f.read(size)
                assert len(b)==size
                vals.append(int.from_bytes(b,'little'))
            yield vals
        assert f.read()==b''

def generate():
    out=root/'replay'
    out.mkdir(exist_ok=True)
    start=time.monotonic()
    log=open(out/'stats.tsv','w',encoding='utf8',buffering=1)
    print('frame','side','choices','families','depth1','depth2','nodes1','nodes2','bytes',sep='\t',file=log)
    count=0
    for j,s,elig,cols,(a,b) in load(0,1087):
        assert j*4+s==count and len(cols)<4096 and len(b.leaves)<65536
        assert max(a.depth,b.depth)<=512
        record=encode([elig,len(cols),pack(cols,111),*fields(a),*fields(b),a.z,b.z])
        if s==0: frame=bytearray()
        frame.extend(record)
        if s==3:
            path=out/f'{j:04}.bin'
            temp=path.with_suffix('.tmp')
            temp.write_bytes(frame)
            temp.replace(path)
        print(j,s,len(cols),len(b.leaves),a.depth,b.depth,sum(a.stats.values()),sum(b.stats.values()),len(record),sep='\t',file=log)
        count+=1
        if count%200==0:print(count,round(time.monotonic()-start,1),flush=True)
    log.close()
    assert count==4348
    print('Generated',count,'records',round(time.monotonic()-start,1),'seconds')

if __name__=='__main__': generate()
