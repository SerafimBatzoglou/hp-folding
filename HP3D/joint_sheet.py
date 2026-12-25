"""A lower bound for BLOCKED_OWNER with common counts for both scan orders."""
from dataclasses import dataclass
from fractions import Fraction as F


@dataclass(frozen=True)
class Profile:
    x: F  # unmatched longs
    g: F  # positive gaps
    r: F  # positive groups
    v: F  # matched longs
    t: F  # overlapping triples of positives
    w: F  # overlapping quadruples
    y: F  # singleton zero runs


@dataclass(frozen=True)
class Scan:
    p: F  # consecutive misses
    a: F  # miss followed by matched long
    b: F  # reserved runs
    u: F  # single with free predecessor
    s: F  # singleton miss before single
    j: F  # nonsingleton miss runs
    z: F  # assigned zero ending reserved run


def spaces(q, i):
    free = 1-q.g-q.v
    f = q.x-i.p
    e = free-i.b
    k = max(0, e-i.b, free-q.r+q.y-i.b)
    last = max(0, i.b-q.v+i.a-i.z)
    near = e+i.u
    wide = max(k, near-i.b)
    far = max(e+max(0, i.u-f)+max(0, last-i.j),
              1-q.x-2*q.v-2*f-i.j)
    triple = max(k, e-i.b+max(i.u-f, last-i.j),
                 1-q.x-3*q.v-3*f-i.j)
    return near, wide, far, triple


def lengths(starts, triples, two, three, four, other):
    """Lower hull on the number of interior positions in a nonsingleton run."""
    pay = [two, three, four, other]
    best = min(pay)*starts
    for k, top in enumerate(pay):
        for h in range(k+1, 4):
            slope = (pay[h]-top)*F(1, h-k)
            if slope <= 0 and all(top+(i-k)*slope <= p for i, p in enumerate(pay)):
                best = max(best, top*starts+slope*(triples-k*starts))
    return best


def trades(q, i, o):
    mu = q.g+q.v
    n1 = 2*q.r+q.t-q.g
    n2 = q.g-q.r-2*q.t+q.w
    last = max(0, o.b-q.v+o.a-o.z)
    tail = max(0, last-n1-n2)
    front = max(0, o.b-n1)
    first = tail-(1-mu)*min(tail, o.s)
    final = front-(1-q.v-q.x+i.p-i.u)*min(front, q.x-o.p)
    middle = max(0, n2-2*q.v)
    pair = max(o.p, q.t-2*(q.x-o.p))
    three = o.j*(1-mu-i.b)
    four = max(0, o.p-2*o.j)
    base = first+final-middle
    c = i.p-i.j
    return c*middle+lengths(i.j, c, pair, base+three, base+four, base)


def direction(q, i, o):
    """Return ordinary surplus terms for one order, before averaging."""
    x, g, v = q.x, q.g, q.v
    m = g+v
    beta = 1-m
    singles = g-x-v
    f, fo = x-i.p, x-o.p
    w, wo = f-i.a, fo-o.a
    y, yo = g-f-i.u, g-fo-o.u
    c, co = i.p-i.j, o.p-o.j
    t, to = max(q.t, m-i.b-i.u), max(q.t, m-o.b-o.u)
    eligible = max(v-i.a, o.a)
    targets = fo*(beta-i.b)+eligible*beta
    hole = (fo-o.s)*y
    active = f*targets+i.s*hole
    short = i.s*(targets+hole)
    loss = 14*x*m+4*(i.p+i.a)*m-9*i.p*(m-o.b)-(9*f+5*i.s)*o.u
    loss -= 2*(f*fo+i.s*o.s+i.s*fo+(f-i.s)*(fo-o.s))*(m-i.u)
    loss -= 9*active+5*short-2*i.s*hole
    loss += 2*((2*active+short)*fo+active*m*(2*f+fo))
    loss -= c*(co*(t+i.u)+o.j*y)+2*f*(co*m+o.j*i.u)
    loss -= (5*(w-i.s)+9*i.a)*targets+5*(w-i.s)*hole
    last = max(0, o.b-v+o.a-o.z)
    end = last-m*min(last, wo)
    loss -= 4*c*end+4*i.a*(singles-m*wo)*(1-x)+9*i.p*o.z*beta
    ordinary = -loss*F(1, 2)+F(5, 2)*trades(q, i, o)
    a, b, l = i.p*o.u, c*to, f*yo
    opposite = 2*f*(m-o.u)*(2*f*(m-o.u)+fo*(m-i.u))
    opposite += 2*(a*(a+b+l)+l*(a+b))+b*(a+b+l)
    opposite += 2*(a*(o.p*i.u+fo*y)+l*o.p*i.u)
    ordinary += opposite*F(1, 4)

    near, wide, _, _ = spaces(q, o)
    _, _, far, triple = spaces(q, i)
    fixed, both = near*far, wide*triple
    zero = v-beta*eligible
    long = v+o.p+(m+i.b)*fo
    n1 = 2*q.r+q.t-g
    initial = long+zero+singles-o.u+max(0, last-n1)
    late = v+x+v-beta*o.z+singles-end
    matched = long+zero+m*wo
    ending = (v+zero+m*o.p+beta*max(0, o.p-wo)
              +i.b*fo+(v+f+i.u)*(fo-o.s))
    side = F(3, 2)*(i.j*initial*fixed+c*late*both)
    side += 3*((f-i.s-i.j)*fixed+(i.a-f+i.s+i.j)*both)*matched
    side += i.s*fixed*(ending+singles-o.u-m*wo)+(w-i.s)*both*(ending+singles)
    return ordinary, side


def margin(q, left, right):
    """Surplus over three quarters of the elementary upper price."""
    base = F(1, 16)*(22*q.g+9*(q.r+q.x+q.v)-4)
    return base+F(1, 2)*sum(sum(direction(q, i, o)) for i, o in ((left, right), (right, left)))
