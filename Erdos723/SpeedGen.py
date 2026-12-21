"""Generate bit planes from grid/BatchXX.lean for the packed outer leaves.
The Lean checker validates all three planes against the stored frame data.
"""
import math, re
from functools import lru_cache
import replay_family as gen

@lru_cache(maxsize=2)
def read_batch(b):
    text = (gen.base/'grid'/f'Batch{b:02}.lean').read_text(encoding='utf8')
    return {(int(j),int(s)): (int(count),data)
            for j,s,count,data in re.findall(
                r'def s(\d+)_(\d+) : Side := ⟨(\d+), \d+, \[ ([^\]]+)\]⟩', text)}

def layers(j,s):
    n, data = read_batch(gen.batch(j))[j,s]
    pitch = 111
    while math.gcd(n,pitch) != 1:
        pitch += 1
    inv = pow(pitch,-1,n)
    mask = (1 << n)-1
    row = ((1 << (pitch*n))-1) // mask
    stripe = ((1 << (pitch*n))-1) // ((1 << pitch)-1)
    planes = [0,0,0]
    entries = re.findall(r'\((\d+),0x([0-9A-F]+)\)',data)
    assert len(entries)==60 and n>0
    for r,w in entries:
        w = int(w,16)
        for t in range(3):
            planes[t] |= (((w & mask) * row) & stripe) << int(r)
            w >>= n
        assert w == 0
    return f'⟨{pitch}, {inv}, '+', '.join(f'0x{x:X}' for x in planes)+'⟩'

def genframe(j):
    b=gen.batch(j)
    for s,src in enumerate(gen.genframe(j)):
        tag=f'{j}_{s}'
        yield src.partition('theorem outer')[0] + f"""def plane{tag} : Layers := {layers(j,s)}
theorem outer{tag} : quickB Batch{b:02}.g{j} {s} cert{tag} plane{tag} = true := by decide +kernel
"""
