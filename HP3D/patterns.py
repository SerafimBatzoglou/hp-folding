"""Enumerate all three gap types, form layer pairs, certify affine lower bounds."""
from collections import Counter
from functools import cache
from itertools import product
from fold import choose, orient, POINTS, route

if not __debug__:
    raise RuntimeError("Assertions required")


def fcc(p):
    x,y,z = p
    return x+y, y+z, z+x


def adj(p, q):
    return sum((x-y)**2 for x,y in zip(fcc(p),fcc(q))) == 2


def check_path(p):
    assert len(set(p)) == len(p)
    assert all(adj(x,y) for x,y in zip(p,p[1:]))


def side(ph, w, word):
    points = tuple(orient(ph,POINTS[c],0) for c in word)
    voids = route(word,w[:len(word)-1])
    chain = [points[0]]
    for q,detour,m in zip(points[1:],voids,w):
        assert len(detour) == m
        chain.extend(orient(ph,p,0) for p in detour)
        chain.append(q)
    check_path(chain)
    return points


def enumerate_sides(ph, stats):
    forms = set()
    for word in product(range(3), repeat=5):
        name = choose(word)
        points = side(ph, word, name)
        stats['five_gap_windows'] += 1
        stats[name] += 1
        for m in (3,4,11,40,41):
            expanded = tuple(x if x != 2 else m+i*2 for i,x in enumerate(word))
            assert side(ph,expanded,name) == points
        forms.add((points,tuple(int(i>0) for i in word[:len(name)])))
    return forms


@cache
def edges(a):
    return sum(adj(x,y) for i,x in enumerate(a) for y in a[:i])


@cache
def crossing(prev, now):
    return sum(adj((x,y,-1),p) for x,y,_ in prev for p in now)


def layer(ph, forms, stats):
    finish, full = {}, {}
    for (a,r),(b,s) in product(forms[ph],forms[ph+1]):
        p, w = a+b, r+s
        check_path(p)
        stats['layer_combinations'] += 1
        x = tuple(sorted(p))
        full[x] = min(full.get(x,99),sum(w))
        for i in range(1,len(p)+1):
            x = tuple(sorted(p[:i]))
            finish[x] = min(finish.get(x,99),sum(w[:i-1]))
    return full,finish


def verify(layers,a,b,c):
    # c*score - a*h - b*g. The final block has no outgoing gap.
    # c-b nonnegative means the lowest gap count at fixed geometry suffices.
    assert c >= b
    potential = {(0,()):0}
    for rounds in range(35):
        new = dict(potential)
        for (ph,prev),v in potential.items():
            for q,g in layers[ph][0].items():
                cost = c*(edges(q)+crossing(prev,q))-(c+a)*len(q)+(c-b)*g
                key = 2-ph,q
                new[key] = min(new.get(key,10**6),v+cost)
        if potential == new:
            break
        potential = new
    else:
        raise ValueError("No stationary certificate found")
    worst = 0
    for (ph,prev),v in potential.items():
        for q,g in layers[ph][0].items():
            score = edges(q)+crossing(prev,q)-len(q)+g
            assert potential[2-ph,q] <= v+c*score-a*len(q)-b*g
        for q,g in layers[ph][1].items():
            score = edges(q)+crossing(prev,q)-len(q)+1+g
            worst = min(worst,v+c*score-a*len(q)-b*g)
    print(f'{c}*score >= {a}*h + ({b})*g + ({worst}), {len(potential)} states, {rounds} rounds')
    return worst


def main():
    stats = Counter()
    forms = [enumerate_sides(i,stats) for i in range(4)]
    layers = {i:layer(i, forms,stats) for i in (0,2)}
    print(dict(stats))
    print("geometric states per phase",[(len(t),len(p)) for t,p in layers.values()])
    assert verify(layers,3,0,1) >= -24
    assert verify(layers,5,2,2) >= -40
    assert verify(layers,48,-8,15) >= -411


if __name__ == '__main__':
    main()
