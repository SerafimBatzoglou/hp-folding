"""Independently expand the short-shift rows and replay every emitted potential."""
from fractions import Fraction as Q
import fourth_run_profile
from check_paired_supports import check
from short_shift_checks import source, checks, added, alg

if __name__ == "__main__":
    arcs = fourth_run_profile.graph()
    assert len(arcs) == 2621
    data = alg.mg.read(alg.FILE,alg.BANDS)
    for label,(band,table) in zip("AB",data.items(),strict=True):
        rows = checks.expansion(band,table,source.RAW,cut=Q(0),starts=True,clearance=True,
                                parent=alg.parent(band),replacement=added)
        check(label,rows,arcs,family="Short",scale=587600000000000000000,width=162,count=210)
