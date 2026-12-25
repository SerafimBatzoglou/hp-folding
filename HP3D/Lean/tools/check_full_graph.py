"""Recover the coefficient comparisons from the physical products,
independent group-price derivation, and decoded Lean rows."""
from check_compact_outer import replay,graph,DIR
from group_prices_checks import comparison,powers
import group_prices as group
import isolated_prices as iso
import loss_prices as loss
import upper_prices as up
from fractions import Fraction as Q
from ast import literal_eval
import re


def test(tag,key,t,case,arcs):
    rows=list(comparison(key,t,case))
    n=len(case[0][0][0])-15
    replay("Full"+tag+"Graph",rows[9 if n==14 else 7:],arcs)
    src=(DIR/f"CompactFull{tag}Test.lean").read_text()
    values=[(int(i),int(j),[Q(w,10**12) for w in literal_eval(row)]) for i,j,row in
            re.findall(r"^  \| (\d+),(\d+) => Merge.readVector (\[.*\])$",src,re.M)]
    m=len(case[0])
    for ij,raw,c,g in zip(powers(range(n),2),case[0],values[:m],values[m:],strict=True):
        assert ij==c[:2]==g[:2]
        assert list(raw[0][n:])==c[2]
        assert [sum(a for b,a in raw[1] if b==s) for s in range(43,50)]==g[2]
        assert min(g[2])>=0
    print(tag,67*m,"pattern comparisons",7*m,"signs")


def run(active):
    arcs=graph()
    tables=iso.read()|up.read()
    band=group.pp.zm.BANDS[0]
    tables[band]=(group.pp.prices()[band],group.read())
    tables[loss.vp.BAND]=loss.read()
    for k,b in zip("ACDEFG",group.pp.zm.BANDS,strict=True):
        if k in active:
            t,cs=tables[b]
            for j,key in enumerate(sorted(cs)):
                test(k+str(j) if len(cs)>1 else k,key,t,cs[key],arcs)


if __name__=="__main__":
    run("ACDEFG")
