"""S113. Independently derive the comparisons and check them edge first."""
from fractions import Fraction
from replay_concentration import replay
from concentration import TARGETS


def verify():
    # S99 at U>=221 gives 9/26 - 1/U, which suffices.
    assert Fraction(9,26)-Fraction(1,221)>=Fraction(15,44)
    targets = {}
    for result in range(20,76):
        v = min(50*result//17,220)
        if 15*v<=44*result:
            continue
        for U in range(44*result//15+1,221):
            if U*9>=(result+1)*26+1 or 34622*U>100000*result+105332:
                continue
            targets[U] = max(targets.get(U,0),result+1)
    assert 44*76>=15*220
    assert targets==TARGETS
    print("capacities",sorted(targets.items()),flush=True)
    replay(targets)


if __name__=="__main__":
    verify()
