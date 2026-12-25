"""Recompute all cubic coefficients of both SHORT_SHIFT tables from Lean."""
from fractions import Fraction as Q
from check_compact_paired import check

MINIMA = (Q(23272422105971912503400853467,129477660000000000000000000000000),
          Q(1889261225498841285908508247,6639880000000000000000000000000))

if __name__ == "__main__":
    for name,low in zip("AB",MINIMA,strict=True):
        check(name,low,family="Sides",support="Short",n=20,first=44,width=162,bits=144)
