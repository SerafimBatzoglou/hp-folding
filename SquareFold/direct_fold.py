"""Square HP folding for the direct proof. No certificate files at run time."""
from bilateral import groups
from coupled_marks import fold as symmetric_draw
from flag_pairs import directed, row
from matched_edges import plans as symmetric
from prior_double import plans as restored
from star import star
from strip import score
from sublist import sublist
from switch_ends import plans as fixed, thin, fold as directed_draw
import inserts
import marked_inserts
import open_cycle
import swing
import unit_switch


def request(word):
    """Return the working word, score threshold and optional end comparison."""
    counts = [word[p::2].count("H") for p in (0,1)]
    m,M = sorted(counts)
    U = 2*m+1+int(M>m)
    if U<=60:
        return word,None,None
    ends = None
    if U in (61,67):
        if len(word)%2==0 and word[0]==word[-1]=="H":
            ends = open_cycle.enhanced if U==61 else open_cycle.candidate
        else:
            U -= 1
    if U<=60:
        return word,None,None
    W = (69*U+199)//200
    c = U if m>=450 else 200*(W-1)//69+1
    if c in (61,67) and c<U:
        c += 1
    if ends:
        assert c==U
    parity = int(counts[0]>counts[1])
    left = [0,0]
    left[parity],left[1-parity] = (c-1)//2,c//2
    chosen = list(word)
    for i,h in enumerate(word):
        if h=="H":
            if left[i%2]:
                left[i%2] -= 1
            else:
                chosen[i] = "P"
    reduced = "".join(chosen)
    assert left==[0,0] and (not ends or reduced==word)
    return reduced,W,ends


def candidates(word,finite):
    """Plans on a padded circle, followed by the finite-range searches."""
    n = len(word)+4+len(word)%2
    sites = [[i for i,h in enumerate(word) if h=="H" and i%2==p] for p in (0,1)]
    x,y = sorted(sites,key=lambda h:(-len(groups(h)),len(h)))
    for step in (1,-1):
        def order(h):
            return h if step==1 else [len(word)-1-i for i in reversed(h)]
        v,w,pairs = max(symmetric(order(x),order(y),n,inner=True),
                        key=lambda p:p[0],default=(0,0,[]))
        if pairs:
            path = symmetric_draw(word[::step],w,pairs)[::step]
            assert score(word,path)>=v
            yield path

    def directed_path(seq):
        v,w,pairs = max(seq,key=lambda p:p[0])
        path = directed_draw(word,w,pairs)
        assert score(word,path)>=v
        return path

    yield directed_path(fixed(thin(x),y,n))
    yield inserts.candidate(word)
    yield marked_inserts.candidate(word)
    if finite:
        strict = len(groups(x))>len(groups(y))
        A,B = (row(x,y,1),row(x,y,-1)) if strict else ([],[])
        yield directed_path(directed(x,y,A,B,n))
        if strict:
            yield directed_path(restored(x,y,n))
        yield swing.improve(word,[(i,0) for i in range(len(word))])
        v,pairs = unit_switch.search(word,x[0]%2)
        path = unit_switch.realize(word,pairs,True)
        assert score(word,path)>=v
        yield path


def fold(word):
    """Return grid vertices in input order, with zero-based indices."""
    if set(word)-set("HP"):
        raise ValueError("Expected a string over H and P")
    chosen,goal,ends = request(word)
    if goal is None:
        if min(word[::2].count("H"),word[1::2].count("H"))<=2:
            return star(word)
        return sublist(word)
    if ends:
        path = ends(word)
        if score(word,path)>=goal:
            return path
    for path in candidates(chosen,chosen.count("H")<=899):
        if score(word,path)>=goal:
            return path
    raise AssertionError(("unmet contact threshold",goal,word))


if __name__=="__main__":
    import sys
    w = sys.argv[1]
    path = fold(w)
    print(score(w,path),path)
