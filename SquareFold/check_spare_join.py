"""Check the separate five-contact drawing in Section 7 of S122."""
from check_cluster_pairs import step


def main():
    row = None
    for a,b,w in [((3,4),(3,2),6),((3,),(3,2),4),((2,),(2,2),4),((4,),(2,2),4)]:
        row = step(row,a,b,w)
    assert row[4,(),()]==0
    usual = step(step(row,(2,),(2,2),4),(3,4),(3,2),6)
    assert max(usual.values())==-2
    low = [0,-1,-1+1j,-2+1j,-2+2j,-1+2j,-1+3j,-1+4j]
    high = [1j,2j,3j,1+3j,2+3j,2+2j,3+2j,3+3j,3+4j,2+4j,1+4j,4j]
    assert len(set(low+high))==len(low+high)
    assert all(abs(a-b)==1 for path in [low,high] for a,b in zip(path,path[1:]))
    assert all(z.imag>1 or (z.imag>=0 and z.real<0) for z in low[1:]+high[1:])
    assert all(z.imag<=4 and (z.imag<4 or z.real>=-1) for z in low+high)
    sites = [low[k] for k in (0,2,5,7)]+[high[k] for k in (0,2,4,7,11)]
    extra = sum(abs(v-u)==1 for i,u in enumerate(sites) for v in sites[:i])-1
    assert extra==5
    print(extra,"new contacts with the outgoing left ray free")


if __name__=="__main__":
    main()
