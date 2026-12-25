"""Generate the finite price families for the 67-pattern capacity certificate.

The 614 original forms are used only to prune a search.  The certificate
checks every retained transition by an explicit sum of integer generators.
"""
from collections import defaultdict, deque
from functools import cache
from itertools import combinations_with_replacement, product
import numpy as np

from compact_prices import DIR, graph
import scan_cone as sc
from run_capacity import demand
from window_sheet import minimize


def features(z):
    d = [sum(c*z[k] for k,c in f.items()) for f in deviations()]
    x = [z[k]+z[k+286] for k in (29,52,71,187,199,203)]
    return tuple(map(int,(*d,*(u-v for u,v in zip(x,x[1:])),x[5],2*z[1]-sum(x))))


@cache
def deviations():
    return sc.deviations()


def generators():
    for r,_ in sc.examples():
        yield r+demand(r)
    for i in range(7):
        yield (0,)*15+sc.unit(7,i)


def project():
    original = [(a,b,features(z)) for a,b,z in graph()]
    edges,colors = minimize(original)
    # Use target, source and label order for the search.
    edges.sort(key=lambda e:(e[1],e[0],e[2]))
    index = {edge:i for i,edge in enumerate(edges)}
    ids = [index[colors[a],colors[b],w] for a,b,w in original]
    assert len(ids) == 2621 and len(edges) == 93 and len(set(colors.values())) == 32
    return edges,[colors[i] for i in range(784)],ids


def normals():
    base = sorted(set(y for f in sc.forms() for y in sc.lift(f)))
    I = np.eye(22,dtype=np.int64)
    d = [*I[9:15],-I[9:15].sum(axis=0)]
    return np.array([a+(0,)*7 for a in base]+
                    [tuple(I[15+t]+i*d[t]+j*(1+int(t==5))*d[t+1])
                     for t in range(6) for i,j in product((-1,1),repeat=2)]+
                    [tuple(I[21]+s*d[6]) for s in (-1,1)])


def add(a,b):
    return tuple(x+y for x,y in zip(a,b,strict=True))


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b,strict=True))


def frontier(edges):
    A = normals()
    @cache
    def features_at(p):
        return A@np.array(p)
    def le(p,q):
        return p[0] <= q[0] and (features_at(p)<=features_at(q)).all()
    adj = defaultdict(list)
    for a,b,w in edges:
        adj[a].append((b,w))
    V = [[] for _ in range(32)]
    V[14].append((0,)*22)
    pending = deque([(14,V[14][0])])
    while pending:
        a,p = pending.popleft()
        if p not in V[a]:
            continue
        for b,w in adj[a]:
            u = add(p,w)
            if any(le(q,u) for q in V[b]):
                continue
            V[b] = [q for q in V[b] if not le(u,q)]+[u]
            pending.append((b,u))
    hops = []
    for a,b,w in edges:
        assert V[a]
        choices = []
        for p in V[a]:
            u = add(p,w)
            possible = [(sub(u,q),q) for q in V[b] if le(q,u)]
            d,q = min(possible,key=lambda t:(t[0][0],sum(map(abs,t[0]))))
            choices.append((q,d))
        hops.append(choices)
    return V,hops


def solve(rays,targets):
    """Search one to three copies explicitly, then fill unused capacities."""
    ans = {}
    for n in range(4):
        for subset in combinations_with_replacement(range(67),n):
            if sum(rays[i][0] for i in subset)>3:
                continue
            u = (0,)*22
            for i in subset:
                u = add(u,rays[i])
            for t in targets.get(u[:15],()):
                if t in ans:
                    continue
                d = sub(t,u)[15:]
                if min(d)<0:
                    continue
                js = list(subset)+[67+i for i,k in enumerate(d) for _ in range(k)]
                assert t == tuple(sum(rays[j][i] for j in js) for i in range(22))
                ans[t] = js
    assert len(ans) == sum(map(len,targets.values()))
    return ans


def pack(xs,k):
    assert all(0 <= x < 2**k for x in xs)
    return hex(sum(x << (i*k) for i,x in enumerate(xs)))


def code(xs):
    assert len(xs)==22
    return pack([x+16 for x in xs],5)


def table(name,ty,values,default):
    rows = "\n".join(f"  | {i} => {v}" for i,v in enumerate(values))
    return f"def {name} : ℕ → {ty}\n{rows}\n  | _ => {default}\n"


def generate(dest=DIR):
    rays = list(generators())
    assert len(rays)==74
    E,C,J = project()
    V,hops = frontier(E)
    targets = defaultdict(set)
    for choices in hops:
        for _,d in choices:
            targets[d[:15]].add(d)
    ans = solve(rays,targets)
    print("prices",sum(map(len,V)),"steps",sum(map(len,hops)),"sums",len(ans))
    tables = [
        f"def state (i : ℕ) := ({pack(C,5)} >>> (5*i)) % 32\n",
        f"def index (i : ℕ) := ({pack(J,7)} >>> (7*i)) % 128\n",
        table("edge","Edge",[f"⟨{a},{b},{code(w)}⟩" for a,b,w in E],"⟨0,0,0⟩"),
        table("ray","ℕ",[code(r) for r in rays],"0"),
        table("prices","List ℕ",["["+",".join(map(code,ps))+"]" for ps in V],"[]"),
        table("steps","List Hop",["["+",".join(f"({code(q)},{ans[d]})" for q,d in hs)+"]"
                                 for hs in hops],"[]")]
    body = "\n".join(tables)
    (dest/"CompactScanData.lean").write_text(f"""module

public import HP3D.CompactScanProject

/-! Generated by Lean/tools/compact_scan.py. The graph, integer directions and local witnesses. -/
@[expose] public section
namespace HP3D.Profile.Compact.Scan

{body}
end HP3D.Profile.Compact.Scan
""")


if __name__ == "__main__":
    generate()
