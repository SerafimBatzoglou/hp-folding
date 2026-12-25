"""Represent all paid prefix paths using an indexed tree."""
from pathlib import Path
from wiring import ROOT

def prefix_data():
    with open(ROOT/'bound'/'arcs.dat') as f:
        edges=[tuple(map(int,l.split())) for l in f]
    records=[1<<21]
    leaves=[]
    known={}
    with open(ROOT/'bound'/'prefixes.txt') as f:
        for line in f:
            size,*path=map(int,line.split())
            assert size==len(path)
            i=0
            for w in path:
                if (i,w) not in known:
                    prev=records[i]
                    src,k,t,v=edges[w]
                    assert src==prev%8192
                    score=(prev>>13)%256+v
                    label=4*((prev>>21)%(1<<64))+k
                    assert label<(1<<64) and score<256 and i<(1<<19) and w<(1<<18)
                    known[i,w]=len(records)
                    records.append(t | score<<13 | label<<21 | i<<85 | w<<104)
                i=known[i,w]
            leaves.append(i)
    assert len(records)==506587 and len(leaves)==252288
    return records,leaves

def packed(f,values,name,width,step=512):
    if len(values)<=step:
        p=sum(v<<(width*j) for j,v in enumerate(values))
        print(f'noncomputable def {name} := Pack.packed {width} (hexNat% "{p:x}")',file=f)
    else:
        mid=len(values)//2
        packed(f,values[:mid],name+'l',width,step)
        packed(f,values[mid:],name+'r',width,step)
        print(f'noncomputable def {name} := Pack.join {mid} {name}l {name}r',file=f)

from layers import OUT,header,intervals

def emit():
    OUT.mkdir(exist_ok=True)
    rows,ids=prefix_data()
    (ROOT/'bound'/'index.txt').write_text("".join(str(i)+"\n" for i in ids))
    prev="Prefix"
    for i in range(8):
        with open(OUT/f'Paths{i}.lean','w') as f:
            header(f,[prev])
            packed(f,rows[len(rows)*i//8:len(rows)*(i+1)//8],'pth'+str(i),122)
            print('end Ratio.Band',file=f)
        prev='Generated.Paths'+str(i)
    with open(OUT/'Paths.lean','w') as f:
        header(f,[prev])
        def build(i,j):
            if j==i+1: return 'pth'+str(i)
            m=(i+j)//2
            k=len(rows)*m//8-len(rows)*i//8
            return f'(Pack.join {k} {build(i,m)} {build(m,j)})'
        print('noncomputable def paths := '+build(0,8),file=f)
        print('end Ratio.Band',file=f)
    prev='Generated.Paths'
    for i in range(32):
        with open(OUT/f'VerifyPaths{i}.lean','w') as f:
            header(f,[prev])
            intervals(f,'paths_ok'+str(i),'Prefix.test paths',
                      len(rows)*i//32,len(rows)*(i+1)//32,step=320)
            print("end Ratio.Band",file=f)
        prev='Generated.VerifyPaths'+str(i)
    with open(OUT/'PrefixProof.lean','w') as f:
        header(f,[prev])
        def proofs(i,j):
            if j==i+1: return 'paths_ok'+str(i)
            m=(i+j)//2
            return f'({proofs(i,m)}.merge {proofs(m,j)})'
        print('theorem paths_ok : Range (Prefix.test paths) 0 506587 := '+proofs(0,32),file=f)
        print("""
theorem path_ok (i : ℕ) (hi : i < 506587) : Prefix.Sound (paths i) :=
  Prefix.sound paths_ok.complete i hi
end Ratio.Band""",file=f)
if __name__=="__main__": emit()
