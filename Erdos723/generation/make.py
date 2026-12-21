"""Generate the complete Lean family-collision input from fam.rs output.
Python 3.11+ with UTF-8 mode. Keep the Rust generator at one thread so that
grid IDs follow the order of pasch.txt.
"""
from fam import grids, inds
from pathlib import Path
from math import gcd
from itertools import combinations
import sys
import ast


def labelled():
    gen = grids()
    ids = [int(l.split()[1]) for l in Path('pasch.txt').read_text().splitlines()[0::2]]
    labels = Path('pasch.txt').read_text().splitlines()[1::2]
    with open('fam.txt') as h:
        stats = [ast.literal_eval(l.split(' ',1)[1]) for l in h if not l.startswith('GRID ')]
    assert len(stats) == len(ids) == 42
    for idx, s, name in zip(ids,stats,labels):
        triples = [sum(1<<p for p in b) for b in ast.literal_eval(name)]
        for g in range(s[3]):
            t,h = next(gen)
            assert [r & ((1<<19)-1) for r in t[6:43]] == triples
            assert len(t) == 111 and all(x.bit_length() <= 30 for x in t)
            yield idx, g, t, h
    assert next(gen,None) is None


def make(k, s, g, t, h, f):
    periods = []
    entries = []
    tests = count = 0
    for j,(e,l) in enumerate(h):
        n = len(l)
        tests += n*count
        count += n
        assert e.bit_count() == 60
        assert e == sum(1 << i for i,m in enumerate(t) if m & t[j] == 0)
        p = n
        while any(gcd(p,q)>1 for q in periods):
            p += 1
        periods.append(p)
        name = f's{k}_{j}'
        entries.append(name)
        rows = []
        for i in inds(e):
            code = sum(1<<(a*n+b) for b,x in enumerate(l) for a in range(3) if (x[a]>>i)&1)
            rows.append(f'({i},0x{code:X})')
        print(f'def {name} : Side := ⟨{n}, {p}, [',',\n'.join(rows),']⟩',file=f)
    packed = sum(x << (30*i) for i,x in enumerate(t))
    print(f'def g{k} : Frame := ⟨{s}, {g}, 0x{packed:X},',', '.join(entries),'⟩',file=f)
    for x,y in combinations(entries,2):
        print(f'set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 30000 in\ntheorem {x}_vs_{y} : check {x} {y} = true := by decide +kernel',file=f)
    print(f'theorem ok{k} : Good g{k} := ⟨',', '.join(f'{x}_vs_{y}' for x,y in combinations(entries,2)),'⟩',file=f)
    return count, tests


if __name__ == '__main__':
    gen = labelled()
    N = F = W = 0
    sizes = [16]+[90]*11+[81]
    with open('stats.tsv','w') as summary:
        for i,size in enumerate(sizes):
            start = N
            count = tests = 0
            name = f'Batch{i:02}'
            with open(f'{name}.lean','w',encoding='utf8') as f:
                print('import grid.Core',file=f)
                print(f'namespace P723.Grid.{name}',file=f)
                for k in range(start,start+size):
                    c,t = make(k,*next(gen),f)
                    count += c
                    tests += t
                print('def frames : List Frame := [',', '.join(f'g{k}' for k in range(start,start+size)),']',file=f)
                print(f'set_option maxRecDepth 30000 in\nset_option maxHeartbeats 4000000 in\ntheorem done : Checked frames {size} {count} {tests} :=',file=f)
                for k in range(start,start+size):
                    print(f'  Checked.cons g{k} ok{k} <|',file=f)
                print(f'  Checked.nil\nend P723.Grid.{name}',file=f)
            print(name, size, count, tests, sep='\t', file=summary, flush=True)
            print(name,size,count,tests,flush=True)
            N += size
            W += tests
            F += count
    assert next(gen,None) is None
    assert (N,F,W)==(1087,1182257,481569524)
