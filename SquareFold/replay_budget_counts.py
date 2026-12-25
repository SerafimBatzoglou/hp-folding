"""S137. Replay with possible achieved scores and separate incidence maxima."""
from replay_lift import compare
from replay_retain_counts import load_edges
from concentration import BUDGET_TARGETS


def verify():
    # S111 forces U <= (100000*s+160000)/34813. Also U > 29*s/10.
    assert 29*34813>10*100000
    last=(1600000-1)//(29*34813-10*100000)
    table={}
    for s in range(20,last+1):
        if 10*(148*s//51)<=29*s:
            continue
        cap=min(26*(s+1)//9,(100000*s+105332)//34622,(100000*s+160000)//34813)
        for u in range(29*s//10+1,cap+1):
            assert u not in table
            table[u]=s+1
    assert table==BUDGET_TARGETS
    requests=[((u-1)//2,u//2,table[u]) for u in sorted(table,reverse=True)]
    print("last possible score",last,"selected counts and requests",requests,flush=True)
    compare(requests,limit=32,coarse=load_edges(42),retighten=True)


if __name__=="__main__":
    verify()
