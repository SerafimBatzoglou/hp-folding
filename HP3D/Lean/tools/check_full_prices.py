"""Independent comparison of the Lean prices and every graph ticket with
the physical patterns and the unshifted rational input tables."""
from ast import literal_eval
from fractions import Fraction as Q
import re
from pattern_pairs_checks import cycle, observe
from check_compact_outer import DIR
import group_prices as group
import loss_prices as loss
import isolated_prices as iso
import upper_prices as up

S=10**12
D=1762800000


def read(name):
    return (DIR/f"Compact{name}.lean").read_text()


def scale(name):
    return int(re.search(r"def scale : ℕ := (\d+)",read(name))[1])


def tickets(name):
    src=read(name).split("def rows :",1)[1].split("noncomputable def tickets",1)[0]
    panels=literal_eval(src.split(":=",1)[1].strip().replace("⟨","(").replace("⟩",")"))
    return panels


def check(ticket,j,s,factor,extra):
    i,rate,terms=ticket
    assert i==j and rate*s==factor
    assert [(a,Q(w*D,factor)) for w,a in terms] == [(a,w) for a,w in extra if w]


def bonus(k,t,counts):
    b={(int(i),int(a)):Q(int(x),S) for i,a,x in
       re.findall(r"^  \| (\d+),(\d+) => (-?\d+)$",read(f"Full{k}Bonus"),re.M)}
    assert b=={(i,a):w for i,row in enumerate(t["H"]) for a,w in enumerate(row) if w}
    pos=0
    offset=0
    for block,stop in enumerate([10,21,35,67]):
        s=scale(f"Full{k}G{block}")
        panel=tickets(f"Full{k}Receipt{block}")
        row=0
        for i,items in zip(range(offset,stop),panel,strict=True):
            for j,a in zip(range(i,67),items,strict=True):
                check(a,row,s,4*counts[i]*counts[j]*S*D,t["G"][pos])
                row+=1
                pos+=1
        offset=stop
    assert pos==2278
    print(k,len(b),"nonzero bonus entries and",pos,"pair tickets")


def linear(tag,t,key,counts):
    k=tag[0]
    axis=t.get("axis",0)
    src=read(f"Full{tag}Fee")
    rows=literal_eval(src.split("def prices :",1)[1].split(":=",1)[1].split("noncomputable",1)[0]
                      .strip().replace("Merge.readVector ",""))
    items=tickets(f"Full{tag}Linear")
    s=scale(f"Full{k}B")
    m=int(re.search(r"def weight : ℕ := (\d+)",read(f"Vertex{k}Masses"))[1])
    v=int(re.search(r"def factor : ℕ := (\d+)",read(f"Vertex{k}Slope"))[1])
    for i,line,panel in zip(range(10),rows,items,strict=True):
        for j,a,ticket in zip(range(67),line,panel,strict=True):
            value,extra=t["B"][67*i+j]
            if type(a)==list:
                unshift=[Q(x,10*S) for x in a]
                for r in range(10):
                    unshift[r]-=20*key[-2]*unshift[10+axis]
                assert tuple(unshift)==value
            else:
                assert Q(a,10*S)==value
            check(ticket,67*i+j,s,2*counts[j]*m*v*S,extra)
    print(tag,"670 individual prices and tickets")


def run(active):
    counts=[observe(cycle(word))[0] for _,word in group.pp.scan_cone.examples()]
    assert len(counts)==67 and min(counts)>0
    tables=iso.read()|up.read()
    band=group.pp.zm.BANDS[0]
    tables[band]=(group.pp.prices()[band],group.read())
    tables[loss.vp.BAND]=loss.read()
    for k,b in zip("ACDEFG",group.pp.zm.BANDS,strict=True):
        if k not in active:
            continue
        t,cs=tables[b]
        bonus(k,t,counts)
        for j,key in enumerate(sorted(cs)):
            linear(k+str(j) if len(cs)>1 else k,t,key,counts)


if __name__=="__main__":
    run("ACDEFG")
