from link_frames import root, extract, order, indices, pack
def branch_order(i,key):
    a,b,assign=key
    def pairs(s,ends):
        free=set(range(10))
        vertices=order(i,s)
        result=[]
        for j in ends:
            k=min(free)
            free.difference_update([k,j])
            result.append(({k,j},set([0,*range(9,17)])-vertices[k]-vertices[j]))
        return result
    left,right=pairs(0,a),pairs(1,b)
    active={c for c in range(25) if all(order(i,0)[j]!=order(i,1)[k] for j in left[c//5][0] for k in right[c%5][0])}
    trace=[]
    while active:
        c=min(active,key=lambda z:(len(left[z//5][1]&right[z%5][1]),z))
        active.remove(c)
        p=assign[c]
        trace.append(p)
        left[c//5][1].remove(p)
        right[c%5][1].remove(p)
    return a,b,trace

def build(i,d,rows):
    rows=sorted(rows,key=lambda r:branch_order(i,r[0]))
    names=sorted(set(r[3] for r in rows))
    data=',\n'.join(f'({batch}.g{n}.oldRows,{perm})' for _,n,perm,batch,_ in rows)
    batches=' ++ '.join(name+'.frames' for name in names)
    support=sum(((d[2]>>(19*k))&524287)<<(30*k) for k in range(43))
    return f"""
def layout{i} : Layout := ⟨{d[0]},{d[1]},0x{support:X}⟩
def data{i} : List (ℕ × ℕ) := [{data}]

theorem paired{i} : paired layout{i} (enumerateFor {i}) data{i} := by decide +kernel

theorem listed{i} : ∀ p ∈ data{i}, p.1 ∈ ({batches}).map Frame.oldRows := by decide +kernel

theorem link{i} : linked {i} layout{i} := by
  refine link_of_checks paired{i} ?_
  intro p hp
  have m := listed{i} p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto
"""
d,per=extract()
for b in range(7):
    s="""import FrameCheck
namespace P723.Matrix
open Grid
set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
"""
    for i in range(b*6,b*6+6):
        s+=build(i,d[i],per[i])
    (root/f'Links{b}.lean').write_text(s+'\nend P723.Matrix\n',encoding='utf8')
