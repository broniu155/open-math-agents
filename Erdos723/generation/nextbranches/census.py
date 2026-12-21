"""Footprint and support census for the common layout, CPython 3.10+.

Run this file with the old pm15-grid-covers.txt argument to cross-check
every orbit, or with no argument to enumerate from scratch.
"""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import ast, json, sys

root = Path(__file__).resolve().parent
groups = [(0,1+2*i,2+2*i,9+2*i,10+2*i) for i in range(4)]
H = groups + [(1,3,5,7,17),(2,4,6,8,18),(0,17,18)]
def edges(T):
    return {e for t in T for e in combinations(t,2)}
def union(T):
    return set().union(*T)
def act(m,T):
    return tuple(sorted(tuple(sorted(m[i] for i in t)) for t in T))
def perm(g,f,s):
    return ((0,)+tuple(1+2*g[i]+(j^s) for i in range(4) for j in range(2))
            +tuple(9+2*g[i]+(j^(f>>i&1)) for i in range(4) for j in range(2))
            +(17+s,18-s))
G = [perm(g,f,s) for g in permutations(range(4)) for f in range(16) for s in range(2)]
assert len(set(G))==768 and all(act(m,H)==tuple(sorted(H)) for m in G)
T = [t for t in combinations(range(9,17),3) if len({(i-9)//2 for i in t})==3]
packs = {X for X in combinations(T,4) if len(edges(X))==12}
assert len(T)==32 and len(packs)==3208
move_to_rep = {}
stabs = {}
while packs:
    X = min(packs,key=lambda Y:(len(union(Y)),Y))
    orbit = {act(m,X):m for m in G}
    assert orbit.keys()<=packs
    for Y,m in orbit.items():
        move_to_rep[Y] = X,tuple(m.index(i) for i in range(19))
    packs.difference_update(orbit)
    stabs[X] = [m for m in G if act(m,X)==X]
    assert len(orbit)*len(stabs[X])==768

def canonical(X,U):
    return min(act(m,U) for m in stabs[X])
old = Counter()
if len(sys.argv)>1:
    for row in Path(sys.argv[1]).read_text().splitlines()[1::2]:
        U = ast.literal_eval(row)
        X,m = move_to_rep[tuple(t for t in U if t in T)]
        old[canonical(X,act(m,U))]+=1
    assert len(old)==2501 and set(old.values())=={1}

def bits(v):
    while v:
        b=v&-v
        yield b.bit_length()-1
        v-=b

def solve(X):
    left = set(combinations(range(19),2))-edges(H)-edges(X)
    idx = {e:i for i,e in enumerate(sorted(left))}
    items = [t for t in combinations(range(19),3)
             if t not in T and edges([t])<=left]
    masks = [sum(1<<idx[e] for e in combinations(t,2)) for t in items]
    cover = [sum(1<<i for i,m in enumerate(masks) if m>>j&1) for j in range(len(left))]
    banned = [0 for _ in items]
    for j,m in enumerate(masks):
        for k in bits(m):
            banned[j]|=cover[k]
    assert len(left)==96 and len(items)==168
    def dfs(rem,pool,taken):
        if not rem:
            U=tuple(sorted([H[-1], *X, *(items[i] for i in bits(taken))]))
            assert len(U)==37 and len(edges(H[:-1]+list(U)))==171
            yield canonical(X,U)
            return
        low=169
        rem_scan=rem
        while rem_scan:
            b=rem_scan&-rem_scan
            c=cover[b.bit_length()-1]&pool
            if not c: return
            n=c.bit_count()
            if n<low: low,choices=n,c
            rem_scan-=b
        for j in bits(choices):
            yield from dfs(rem^masks[j],pool&~banned[j],taken|(1<<j))
    return Counter(dfs((1<<96)-1,(1<<168)-1,0))

records=[]
with (root/'covers.txt').open('w') as fp:
    for k,X in enumerate(stabs):
        answers=solve(X)
        for U,n in sorted(answers.items()):
            assert len(stabs[X])%n==0
            if len(sys.argv)>1: assert old.pop(U)==1
            print('Shape',k,file=fp)
            print(list(U),file=fp)
        d=dict(shape=k,points=len(union(X)),triples=X,stabilizer=len(stabs[X]),
               normalized=sum(answers.values()),classes=len(answers),
               labelled=768//len(stabs[X])*sum(answers.values()))
        records.append(d)
        print(k,d['points'],d['normalized'],d['classes'],flush=True)
assert not old
assert sum(r['classes'] for r in records)==2501
assert sum(r['labelled'] for r in records)==1888512
(root/'support.json').write_text(json.dumps(records,indent=1))
