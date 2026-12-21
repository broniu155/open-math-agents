"""Translate the independent census inputs to natural-number certificates."""
from pathlib import Path
import json
from family_cert import pack
root=Path(__file__).resolve().parent/'branch'
def write(name,s):
    (root/(name+'.lean')).write_text(s+'\nend P723.Branch\n',encoding='utf8',newline='\n')
def emit(i):
    tag=f'{i:02}'
    d=json.loads((root/f'input{tag}.json').read_text())
    m,h,t,xs,z=[int(v,16) for v in d['words']]
    n=d['n']
    assert d['depth']<64
    s='import branch.Checker\nnamespace P723.Branch\nset_option maxHeartbeats 900000000\nset_option maxRecDepth 50000\n'
    for name,val in zip('mhtxz',[m,h,t,xs,z]):
        s+=f'def {name}{tag} : ℕ := 0x{val:X}\n'
    s+=f'theorem searched{tag} : search m{tag} {n} h{tag} t{tag} x{tag} z{tag} = true := by decide +kernel\n'
    s+=f'#print axioms searched{tag}\n'
    length=64
    hits=[(h>>(193*k))&((1<<168)-1) for k in range(96)]
    def witness(j):
        x=(xs>>(168*j))&((1<<168)-1)
        assert x.bit_count()==32
        choices=[k&x for k in hits]
        assert all(c.bit_count()==1 for c in choices)
        return pack([c.bit_length()-1 for c in choices],8)
    for a in range(0,n,length):
        b=min(n,a+length)
        u=pack([witness(r) for r in range(a,b)],768)
        s+=f'def w{tag}_{a} : ℕ := 0x{u:X}\n'
        s+=f'theorem ok{tag}_{a} : checkRows h{tag} t{tag} x{tag} {a} {b-a} w{tag}_{a} = true := by decide +kernel\n'
    s+=f'#print axioms ok{tag}_{a}\n'
    write('Data'+tag,s)
if __name__=='__main__':
    for i in range(2,17):emit(i)
