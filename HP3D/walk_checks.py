"""Independent physical audit and exhaustive small HP words."""
from itertools import product
from collections import Counter
from random import Random
from fold import thin, wide, score


def audit(s, w):
    def square(p,q):
        return sum((a-b)**2 for a,b in zip(p,q))
    pos = [(x+y,y+z,x+z) for x,y,z in w]
    assert len(w) == len(s) == len(set(pos))
    assert all(square(a,b)==2 for a,b in zip(pos,pos[1:]))
    owner = {}
    value = 0
    for i,(x,y,z) in enumerate(pos):
        if s[i] == 'P':
            continue
        for a,b,c in DELTAS:
            if owner.get((x+a,y+b,z+c),i) <= i-2:
                value += 1
        owner[x,y,z]=i
    return value


DELTAS = [u for u in product((-1,0,1),repeat=3) if sum(t*t for t in u)==2]


def words():
    for size in range(12):
        for s in product('HP',repeat=size):
            yield ''.join(s)
    rng = Random(8171)
    for t in range(500):
        m = rng.randrange(20,180)
        choices = [0]*(t%8)+[1,2,3,4,5,6,13,24,55]
        yield 'H'.join('P'*rng.choice(choices) for _ in range(m))
    for prefix in ('','H','HH','PPP'):
        for unit in ('HHHHH','HP','HPP','HPHPHPPHHHHH','HHHHPHPPPHHP'):
            yield prefix+unit*100+'P'*99


def main():
    stats = Counter()
    for s in words():
        h = s.count('H')
        g = len([x for x in s.strip('P').split('H') if x])
        walks = [thin(s),thin(s,1),wide(s),wide(s[::-1])[::-1]]
        scores = [audit(s,w) for w in walks]
        assert scores == [score(s,w) for w in walks]
        if h>=3:
            assert max(scores[:2]) >= 8*(h//3)-5+(0,3,5)[h%3]-h+1+g
        if h:
            for v in scores[2:]:
                assert v>=3*h-24 and 2*v>=5*h+2*g-40 and 15*v>=48*h-8*g-411
        stats.update(strings=1,walks=len(walks),residues=len(s))
    print(dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use assertions')
    main()
