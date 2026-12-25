"""Independent, all-slack checks on the single-branch and paired-turn data.

Read only point lists, without the contact lists or proofs. Boxes live in
the sum, difference, z coordinates of the local frame. No word enumeration.
"""
from itertools import product, accumulate
from math import inf
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent / "Lean/CubicHP"
if not __debug__:
    raise RuntimeError("Run without -O to enable every test")
ARC = re.compile(r"⟨\(([-0-9,]+)\),\(([-0-9,]+)\),\.(\w+)⟩")
TURNS = [
    ("YXZy","XYZYxZyxzy","22","2224",(-2,0),(-2,4,-5,7)),
    ("YXZy","XYZZxxzy","22","2222",(-2,0),(-2,0,5,0)),
    ("YXZy","XYZyZYxxzy","22","2422",(-2,0),(-2,6,8,0)),
    ("YXZXyx","XYYxZZyxzy","24","2224",(-2,5),(-2,-4,0,7)),
    ("YXYZyy","XYZZxxzy","24","2222",(0,-3),(-2,0,5,0)),
    ("YzXXyZZx","YXZYxyxy","44","2222",(-3,-5),(0,4,-5,7)),
    ("YXXZyx","XzYYZZxyxy","24","82",(-2,5),(7,9)),
]


def pt(s):
    p = tuple(map(int,s.split(',')))
    assert len(p) == 3
    return p


def adj(p,q):
    return sum(abs(x-y) for x,y in zip(p,q)) == 1


def boxes(p,k,off,width=None):
    x,y,z = p
    s,d = x+y,y-x
    assert z <= 0
    lo,hi = s-(k in ('minus','inner')),s+(k in ('plus','inner'))
    vertical = k in ('dot','drop')
    if width is not None:
        assert 0 <= lo <= hi < 2*width and d >= 0
    else:
        assert (vertical and x == 0 and y in (0,1)) or (
            d >= 2 and x <= 0 and y >= 1 and 0 <= lo <= hi <= 3)
    return ((lo,hi),(d,d) if vertical else (d+off,inf),
            (-inf,z-off) if k == 'drop' else (z,z))


def occupied(p,q,k,width=None):
    assert adj(p,q)
    if k == 'fixed':
        return [boxes(p,'dot',0,width)]
    if k == 'vert':
        assert p[:2] != q[:2]
        a,b = 'drop','drop'
    elif k in ('up','down'):
        assert p[2] != q[2]
        a = b = 'plus' if k == 'up' else 'minus'
    else:
        assert k in ('out','back') and q[0]-p[0] == (1 if k=='out' else -1)
        a,b = ('inner','plus') if k == 'out' else ('plus','inner')
    return [boxes(p,a,0,width),boxes(q,b,1,width)]


def extra(q,i):
    early = [(4,1) if not i else (2,int(i != j)) for j in range(1,q)]
    late = [(2,1)]*(q+1)
    if q == 2 and i != 1:
        late[0] = (2,0) if i == 2 else (4,1)
    return [(2,0)]+early+[(3,1)]+late+[(5,1)]


def boost(q,i):
    if i < 2:
        prefix = [(3,0),(3,0) if not i else (5,1)]
        turn,end = (3,1),(5,1)
    else:
        prefix = [(5,1),(3,1)]
        turn = (3,0) if i < 4 else (5,1)
        end = (5,0) if not i%2 else (7,1)
    return prefix+[(2,1)]*(q-1)+[turn]+[(2,1)]*(q+1)+[end]


def all_specs():
    for q in range(2,29):
        for i in range(max(3,q)):
            yield f"r{q}_{i}",extra(q,i),2*q+1
    for q in range(1,4):
        for i in range(6):
            yield f"wide{q}{i}",boost(q,i),2*q+2
    for i,gaps in enumerate(["5222323245","725432225","535433225","522352535"]):
        yield f"oct{i}",[(int(x),int(i != 0 or j != 5)) for j,x in enumerate(gaps)],8


def check_path(body,spec,required,pairs=None):
    prev = (0,0,0)
    occupied_so_far, marks = [], []
    pieces = re.split(r"\],\s*\[",body)
    assert len(pieces) == len(spec)
    for part,expected in zip(pieces,spec):
        marks.append(prev)
        edges = ARC.findall(part)
        assert (len(edges),sum(k!='fixed' for _,_,k in edges)) == expected
        for x,y,k in edges:
            p,q = pt(x),pt(y)
            assert p == prev
            prev = q
            region = occupied(p,q,k)
            for box in region:
                for old in occupied_so_far:
                    assert any(b<c or d<a for (a,b),(c,d) in zip(box,old))
            occupied_so_far.extend(region)
    assert prev == (1,1,0)
    assert all(size >= 2 for size,_ in spec)
    if pairs:
        assert all(adj(marks[i],marks[j]) for i,j in pairs)
    assert sum(adj(p,q) for i,p in enumerate(marks) for q in marks[i+1:]) >= required


def check_branches():
    expected = {k:(spec,r) for k,spec,r in all_specs()}
    assert len(expected) == 428
    for file in [ROOT/"ElasticRows.lean",ROOT/"OctetRows.lean",*(ROOT/"Extra").glob("H*.lean")]:
        for name,body in re.findall(r"def (\w+) : Route :=(.*?)\n\ntheorem",file.read_text(),re.S):
            check_path(body,*expected.pop(name))
    assert not expected
    print("428 single paths passed for arbitrary simultaneous even extensions")


def turn(k):
    row = TURNS[k-1]
    marks, zones = [], {}
    arcs = []
    for j in (0,1):
        word,base,extensions = row[j],row[j+2],row[j+4]
        positions = list(accumulate(map(int,base),initial=0))
        assert positions[-1] == len(word) and len(extensions) == len(base)
        for i,e in enumerate(extensions):
            assert e == 0 or positions[i] < abs(e) <= positions[i+1]
        vertices = [(j,0,0)]
        for i,c in enumerate(word,1):
            p = vertices[-1]
            delta = 1 if c.isupper() else -1
            q = tuple(p[a]+delta*(c.lower()=='xyz'[a]) for a in range(3))
            assert adj(p,q)
            kind = 'fixed'
            if i in extensions or -i in extensions:
                assert c.lower() != 'z' and 1 < i < len(word)
                kind = 'up' if i in extensions else 'down'
            arcs.append((p,q,kind))
            vertices.append(q)
        assert vertices[-1] == (1-j,0,1)
        marks.append([vertices[i] for i in positions])
        for i,(x,y,z) in enumerate(vertices):
            assert min(x,y) >= 0 and -1 <= x-y <= 2
            if 0 < i < len(word):
                assert x >= 2 or y >= 1
            # Include every possible visit on each vertical column.
            signs = [e for e in extensions if e and abs(e) in (i,i+1)]
            low = -inf if any(e<0 for e in signs) else z
            high = inf if any(e>0 for e in signs) else z
            prior = zones.setdefault((x,y),[])
            assert all(b < low or high < a for a,b in prior)
            prior.append((low,high))
    raw = (ROOT/"TipRows.lean").read_text().split(f"def row{k} : Row :=")[1].split("theorem")[0]
    assert arcs == [(pt(p),pt(q),d) for p,q,d in ARC.findall(raw)]
    pairs = [(1,1),(2,3)] if k == 6 else [(1,0),(1,1)]
    assert all(adj(marks[0][i],marks[1][j]) for i,j in pairs)


def main():
    check_branches()
    for i in range(1,8):
        turn(i)
    for p,q,r,s,t,w in product((2,4,6),repeat=6):
        if q == 2:
            k = 1 if w>=4 else 2 if s==2 else 3
        else:
            k = 7 if r+s+t>=8 else 4 if w>=4 else 5 if p==2 else 6
        row = TURNS[k-1]
        for j,gaps in enumerate(((p,q),(r+s+t,w) if k==7 else (r,s,t,w))):
            for x,b,e in zip(gaps,map(int,row[j+2]),row[j+4],strict=True):
                assert x == b or (e and x >= b)
    print("All seven pairs of turns passed the clearance, contact and gap tests")


if __name__ == "__main__":
    main()
