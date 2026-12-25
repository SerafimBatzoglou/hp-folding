"""Independent tensor expansion of the four bands from 1/20 to 3/40."""
from fractions import Fraction as Q
from check_compact_paired import check

MINIMA = [
    Q(1208551802716063912747168427,7440925700000000000000000000000),
    Q(60997071332790139839703425717,476219244800000000000000000000000),
    Q(5632349079030383835524055177,37204628500000000000000000000000),
    Q(22156862425866715552321,159237304687500000000000000),
]


if __name__ == "__main__":
    for name,low in zip("ABCD",MINIMA,strict=True):
        check(name,low,family="Rates",support="Four",n=18 if name=="A" else 20,
              first=38 if name=="A" else 42,width=152)
