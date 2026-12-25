"""Independently expand both exception support tables and replay the emitted potentials."""
from fractions import Fraction as Q
from check_paired_supports import check
from paired_cubic_checks import expansion
from clearance_overlap_checks import RAW
import fourth_run_profile
from lean_exception import inputs, MINIMA

SCALE = 587600000000000000000

if __name__ == "__main__":
    arcs = fourth_run_profile.graph()
    assert len(arcs) == 2621
    for label,(band,table),low in zip("AB",inputs().items(),MINIMA,strict=True):
        rows = expansion(band,table,RAW,cut=Q(0),starts=True,clearance=True,exception_minimum=low)
        check(label,rows,arcs,family="Except",width=152,scale=SCALE,count=210)
