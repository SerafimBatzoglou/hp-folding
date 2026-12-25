"""Two certificates for the small-G exception, with no positive floor on x."""
from fractions import Fraction as Q
from pathlib import Path

import middle_gap as m
from middle_gap import base, ss, co, fp, CUT, CAP

BANDS = ((Q(157,1000),Q(173,1000)),(Q(173,1000),Q(204,1000)))
MINIMA = (Q(23608649552774744931150172937463,1268017883600000000000000000000000000),
          Q(28908946037517990507427845262345951,25360357672000000000000000000000000000))


def inputs():
    return m.read(Path(__file__).with_name("lean_exception_weights.txt"), BANDS)


def margin(h,x,g,r,v):
    return base.target(h,g,r,x+v)-(443707*h-414674*g-207483*r)/Q(100000)


def tests_at(z, band, cut, cap):
    tests = list(base.conditions(z,band,cut,cap))
    tests[31:33] = [-margin(*z[:5]),-tests[31]]
    return tests


def forms(q,band,cut,cap):
    f = list(m.forms(q,band,cut,cap))
    h,x,g,r,v = ss.feature(q,cut)[:5]
    a = base.target(h,g,r,x+v)
    offer = 3*(5*h-g/2-3*(r+x+v)/4)/4+Q(14,5)*(Q(51,1000)*h-x)
    f[35:38] = [margin(h,x,g,r,v),offer-a,x]
    return f


def auxiliary(q,z,band):
    h,x,g,r,v,a,b = base.state(fp.convert(q),CUT)
    c,C = q[18:20]
    return (fp.auxiliary(q,z,band,CUT,starts=False,slots=False,center=Q(3,25))
            +co.flow(h,x,g,r,v,a,b,c,z,0,band,CUT,CAP,xmin=Q(0))
            +co.flow(h,x,g,r,v,b,a,C,z,286,band,CUT,CAP,xmin=Q(0)))


def check():
    from clearance_overlap_checks import RAW
    from paired_cubic_checks import expansion, verify_graph
    assertions = []
    for (band,table),low in zip(inputs().items(),MINIMA,strict=True):
        expanded = expansion(band,table,RAW,cut=CUT,starts=True,clearance=True,exception_minimum=low)
        rows = base.supports(band,table[0],auxiliary=auxiliary,cut=CUT,cap=CAP,
                             more=ss.MORE,tests_at=tests_at)
        for pairs,cost in zip(rows,expanded,strict=True):
            reference = dict(pairs)
            assert reference.keys() == cost.keys()
            if reference:
                idx = min(reference)
                scale = cost[idx]/reference[idx]
                assert scale > 0 and all(scale*a == cost[k] for k,a in pairs)
        assertions.extend(expanded)
    assert len(assertions) == 420
    verify_graph(assertions,four=True,starts=True,clearance=True)


if __name__ == "__main__":
    check()
