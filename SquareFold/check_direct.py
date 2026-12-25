"""One finite comparison for the 69/200 proof. Unit formulation."""
from fractions import Fraction
from itertools import product
from math import comb
from check_retain_counts import tables
from check_lift import compare


def polynomial(r,k,i,j):
    m=450+r
    N,L=m+i,m+j
    T=1+Fraction(69,100)*(N+L+1)
    s=L+k
    return (2*(N*L+2*m-124)-T*s)*(L+s-T)-s*s*(T-s)


def verify():
    # Expand in the nonnegative binomial basis by finite differences.
    for i,j in ((0,0),(1,0),(0,1)):
        coeff={}
        for a in range(4):
            for b in range(4-a):
                coeff[a,b]=sum((-1)**(a+b-r-k)*comb(a,r)*comb(b,k)*polynomial(r,k,i,j)
                               for r,k in product(range(a+1),range(b+1)))
        print((i,j),coeff,flush=True)
        assert min(coeff.values())>0
    cases={200*(w-1)//69+1:w for w in range(22,312)}
    cases.update({62:22,68:24})
    assert len(cases)==292 and max(cases)<=900
    for U in range(61,901):
        w=(69*U+199)//200
        c=max(v for v in cases if v<=U)
        assert cases[c]==w and (c==U or c not in (61,67))
    compare(cases,limit=42,coarse=tables(42),retighten=True,direct=True)


if __name__=="__main__":
    verify()
