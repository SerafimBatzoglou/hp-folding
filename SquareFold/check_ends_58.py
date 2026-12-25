"""S141. A linear comparison at m=28,29, including words without H ends."""
from check_lift import compare
from check_retain_counts import tables
from concentration import ENDS_TARGETS


if __name__=="__main__":
    assert ENDS_TARGETS=={59:21,60:21}
    requests={58:21,**ENDS_TARGETS}
    assert all(26*t>=9*U and 100000*(t-1)>=34622*U-105332
               for U,t in requests.items())
    compare(requests,limit=20,coarse=tables(20),retighten=True,selected={58:31})
