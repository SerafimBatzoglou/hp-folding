"""Rows exposing five or six consecutive gaps, including their reflections."""
from functools import cache
from terraces import routes

# Mandatory width and inclusive intervals of sites at depths 1,2,... .
SHAPES=(
    (3,(1,3),(1,4),(2,2)),
    (3,(1,3),(1,4),(2,3)),
    (4,(1,3),(1,4),(2,2)),
    (4,(1,4),(1,4),(2,2)),
    (4,(1,4),(1,4),(2,3)),
    (4,(1,4),(1,4),(3,4)),
    (3,(1,2),(1,3),(2,4),(2,4)),
    (3,(1,3),(1,3),(2,4),(4,5)),
    (3,(1,3),(1,3),(3,4),(4,5)),
    (4,(1,3),(1,3),(3,4),(4,5)),
)


def retained(k,x):
    count=x.bit_count()
    if count<4:
        return False
    left=x.bit_length()-count
    right=k-(x&-x).bit_length()-count
    return min(left,right)<=3


@cache
def unfiltered():
    out=[]
    for w,*intervals in SHAPES:
        h=frozenset((x,y) for y,(a,b) in enumerate([(0,w-1)]+intervals)
                    for x in range(a,b+1))
        for shape in (h,frozenset((w-1-x+y,y) for x,y in h)):
            out.append((w,shape,routes(shape,(w-1,0))))
    return out


def supplement():
    return [(w,h,{x:t for x,t in table.items() if retained(len(h),x)})
            for w,h,table in unfiltered()]
