"""Generate the finite patch used for the edge triangle reduction."""
from itertools import product, combinations

def pt(i,j):
    return (i%6,j%6)

def color(z):
    return (z[0]+2*z[1])%3

def cells(x,y,steps):
    return tuple(pt(x+i,y+j) for i,j in steps)

def tables():
    grid = list(product(range(6),repeat=2))
    holes = [cells(t,t,[(0,0),(1,0),(2,0),(1,1),(0,2),(0,1)]) for t in (0,2,4)]
    deleted = set()
    names = {}
    for i,h in enumerate(holes):
        for u,v in combinations(h[1::2],2):
            deleted.add(frozenset([u,v]))
        for p,x in enumerate(h):
            assert color(x) == p%3 and x not in names
            names[x] = 6+2*i+p//3
    for c in range(3):
        free = [p for p in grid if color(p) == c and p not in names]
        assert len(free)==6
        for i,p in enumerate(free):
            names[p] = i

    def faces(steps):
        result = []
        for i,j in grid:
            f = cells(i,j,steps)
            if all(frozenset(e) not in deleted for e in combinations(f,2)):
                result.append(tuple(names[p] for p in sorted(f,key=color)))
        return result

    us = faces([(0,0),(1,0),(0,1)])
    vs = faces([(1,0),(0,1),(1,1)])
    assert len(us) == 27 and len(vs) == 33
    data = {}
    for edge,(x,y) in zip(('ac','ab','bc'),[(0,2),(0,1),(1,2)]):
        rim = [(i,i^1 if edge == 'ac' else i) for i in range(6,12)]
        data[edge] = [(u[x],u[y]) for u in us] + rim
        assert len(set(data[edge])) == 33
        assert set(data[edge]) == {(v[x],v[y]) for v in vs}
    vs.sort(key=lambda t:data["ac"].index((t[0],t[2])))
    for k,(x,y) in zip(('ab','bc'),[(0,1),(1,2)]):
        perm = [data[k].index((v[x],v[y])) for v in vs]
        data["v"+k] = perm
        data["via"+k] = [perm.index(i) for i in range(33)]
    return data

def source():
    data=tables()
    out="""module

public import CubicHP.Packing
public import Mathlib.Data.Fin.VecNotation

/-! A local tripartite graph with 12 vertices per color.
    Regenerate with make_patch.py. Every entry is checked in Lean. -/
@[expose] public section
namespace CubicHP.Patch
"""
    for k,row in data.items():
        out += "\ndef "+k+" : Fin 33 → "+("Fin 12 × Fin 12" if len(k)==2 else "Fin 33")+" :=\n  !["
        out += ",\n    ".join(",".join(str(x).replace(" ","") for x in row[i:i+6]) for i in range(0,33,6))
        out += "]\n"
    return out+"\nend CubicHP.Patch\n"

def certificate():
    data = tables()
    lines = []
    seen = {0}
    edges = [(i,data["via"+k][i],k) for i in range(27) for k in ("ab","bc")]
    while len(seen)<33:
        for a,b,k in edges:
            if (a in seen)!=(b in seen):
                i,j = (a,b) if a in seen else (b,a)
                step = "(h %d (by decide)).%s" % (a, "1" if k=="ab" else "2")
                if j==a:
                    step += ".symm"
                lines.append("  have f%d : f 0 = f %d := f%d.trans %s" % (j,j,i,step))
                seen.add(j)
                break
        else:
            raise AssertionError("disconnected face graph")
    return """module

public import CubicHP.Torus
import Mathlib.Tactic.FinCases

/-! Explicit spanning tree of the adjacency graph on V faces
    after contracting each U face to its AC neighbor. -/
@[expose] public section
namespace CubicHP.Patch

theorem propagate {α : Type} (f : Fin 33 → α)
    (h : ∀ i : Fin 33, i.val < 27 → f i = f (viaab i) ∧ f i = f (viabc i)) :
    ∀ i, f 0 = f i := by
  have f0 : f 0 = f 0 := rfl
""" + "\n".join(lines) + """
  intro i
  fin_cases i
""" + "\n".join("  · exact f%d" % i for i in range(33)) + """

end CubicHP.Patch
"""

if __name__ == '__main__':
    import sys
    print(certificate() if sys.argv[1:] == ["tree"] else source(), end='')
