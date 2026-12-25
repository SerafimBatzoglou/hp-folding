"""S74. Marked-arm optimization with hook contacts at either end of a rise."""

from functools import lru_cache
from hook_pairs import hooked_arm
from ledger import transitions
from strip import Move, link, mirror


def split(circle,i,length,sign):
    """First internal opposite-parity H at least three steps from either end."""
    return next((t for t in range(3,length-2,2) if circle[(i+sign*t)%len(circle)]=="H"),0)


@lru_cache(None)
def detours(bits,f):
    # One bit per side. The near mask is the subset of hooks pointing
    # to the incoming rung, and the others point to the outgoing rung.
    result = []
    for near in range(4):
        if (near & bits)!=near or (near & f)!=near:
            continue
        far = bits-near
        payment = bits.bit_count()+int(bits==3 and not (near and far))
        result.append((3-far,payment,(bits,near)))
    return tuple(result)


@lru_cache(None)
def options(a,b,f,bits):
    if not bits or a in (4,5) or b in (4,5):
        return transitions(a,b,f)
    return transitions(a,b,f)+detours(bits,f)


def draw(d,e,code,left,right):
    bits,near = code
    rise = link(d,e,0)
    a = hooked_arm(d,left,not (near&1)) if bits&1 else rise.left
    b = mirror(hooked_arm(e,right,not (near&2))) if bits&2 else rise.right
    return Move(a,b,3-(bits-near),"hook")


def proof_options(i,j,f):
    """A hook label stands for a long gap with its ordinary marks ignored."""
    bits = int(i==6)+2*int(j==6)
    return options(0 if i==6 else i,0 if j==6 else j,f,bits)


def price(x,y,limit):
    from boundary_marks import price as base
    i,u = x
    j,v = y
    p,q = sorted((i,j))
    if q<6:
        return base(x,y,limit)
    gross = (1,1,1,2 if limit==1 else 1,0,0,5)[p]
    return gross-((u or v) if limit==1 else (u!=v))


def best_price(x,y,limit):
    """Use a mark or a hook independently on each transition."""
    (i,t),u = x
    (j,s),v = y
    return max(price((a,u),(b,v),limit)
               for a in ((i,6) if t else (i,))
               for b in ((j,6) if s else (j,)))
