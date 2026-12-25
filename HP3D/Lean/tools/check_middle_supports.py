"""Independently expand all nine middle support tables and replay the emitted potentials."""
from fractions import Fraction as Q
from check_paired_supports import check
from paired_cubic_checks import expansion
from clearance_overlap_checks import RAW
import fourth_run_profile
import middle_gap
import gap_products

SCALE = 587600000000000000000

if __name__ == "__main__":
    arcs = fourth_run_profile.graph()
    assert len(arcs) == 2621
    tables = sorted((gap_products.read() | middle_gap.read()).items())
    for label,(band,table) in zip("ABCDEFGHI",tables,strict=True):
        rows = expansion(band,table,RAW,cut=Q(0),starts=True,clearance=True)
        check(label,rows,arcs,family="Middle",width=152,scale=SCALE,count=210)
