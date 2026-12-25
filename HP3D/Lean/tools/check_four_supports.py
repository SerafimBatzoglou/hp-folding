"""Check the first FOUR_PRICES and the three SHARED_STARTS certificates as emitted."""
from fractions import Fraction as Q
from check_paired_supports import check
from paired_cubic_checks import expansion, retained
import four_prices
import fourth_run_profile
import shared_starts

SCALE = 65223600000000000000000

if __name__ == "__main__":
    _, near = retained()
    arcs = fourth_run_profile.graph()
    assert len(arcs) == 2621
    band = four_prices.BANDS[0]
    tables = {band:four_prices.read()[band],**shared_starts.read()}
    for label,(band,table) in zip("ABCD",tables.items(),strict=True):
        rows = expansion(band,table,near,cut=Q(1,20),starts=label!="A")
        check(label,rows,arcs,family="Four",width=152,scale=SCALE,count=171 if label=="A" else 210)
