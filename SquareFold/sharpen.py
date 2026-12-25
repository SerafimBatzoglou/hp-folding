"""Strict lower bound on nested opposite pairs for all two-color counts."""


def count(x,y):
    a,b = max(x,y),min(x,y)
    if b < 2:
        return b
    strict = b - (b*(b-1)-1)//(2*a)
    runs = min(a//2, b - b*(b-1)//(2*(a+1)))
    return max(strict,runs)
