"""S140. Enumerate achieved scores and replay from incident edges."""
from replay_lift import compare
from replay_retain_counts import load_edges
from concentration import EXCEPT_TARGETS


def verify():
    assert 200*34813>69*100000
    last=(69*160000-1)//(200*34813-69*100000)
    table={}
    for s in range(40,last+1):
        if 69*(29*s//10)<=200*s:
            continue
        cap=min(26*(s+1)//9,(100000*s+105332)//34622,(100000*s+160000)//34813)
        for u in range(max(116,200*s//69+1),cap+1):
            assert u not in table
            table[u]=s+1
    assert table==EXCEPT_TARGETS
    requests=[((u-1)//2,u//2,table[u]) for u in sorted(table,reverse=True)]
    print("last possible score",last,"selected counts and requests",requests,flush=True)
    compare(requests,limit=42,coarse=load_edges(42),retighten=True)


if __name__=="__main__":
    verify()
