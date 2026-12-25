"""Compare all joint rows with the physical product expansion and check every quotient arc."""
import fourth_run_profile
from joint_clearance_checks import jc, rows
from check_paired_supports import check

if __name__ == "__main__":
    arcs = fourth_run_profile.graph()
    assert len(arcs) == 2621
    for label,i in zip("AB",(0,286),strict=True):
        data = [r for band in jc.BANDS for r in rows(band,i)]
        check(label,data,arcs,family="Plane",scale=1762800000000000000,width=114,count=203)
