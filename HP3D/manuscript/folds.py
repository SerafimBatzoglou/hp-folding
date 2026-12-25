"""Reproduce the plate from the HP3D solver or check its saved Cartesian data."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
DATA = HERE / "folds.json"
VIEWER = HERE / "folds.html"
WORDS = ("HPHPPHPPPH", "HHP"*3 + "HH" + "P"*10 + "HHP"*4 + "HH", "HP"*17 + "H")

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def squared(a, b):
    return sum((x-y)**2 for x,y in zip(a,b))


def contact_pairs(word, points):
    """One-based residue numbers, excluding chain edges."""
    return [[i+1,j+1] for i,j in combinations(range(len(word)), 2)
            if j-i > 1 and word[i] == word[j] == "H" and squared(points[i],points[j]) == 2]


def hydrophobic(fold):
    return [pt for c,pt in zip(fold["word"], fold["xyz"]) if c == "H"]


def validate(folds):
    assert len(folds) == 3
    for label, word, score, f in zip("ABC", WORDS, [6,44,53], folds):
        points = f["xyz"]
        assert f["word"] == word and f["panel"] == label
        assert len(points) == len(word) == len(set(map(tuple, points)))
        assert points[0] == [0,0,0]
        assert all(len(q) == 3 and all(type(x) is int for x in q)
                   and sum(q)%2 == 0 for q in points)
        assert all(squared(a,b) == 2 for a,b in zip(points, points[1:]))
        assert f["contacts"] == contact_pairs(word, points)
        assert score == len(f["contacts"])
        print(label, len(word), "residues,", word.count("H"), "H,", score, "contacts")
    a,b,c = folds
    assert hydrophobic(b) == hydrophobic(c)
    assert b["word"].count("P") == c["word"].count("P") == 17
    loop = b["xyz"][10:22]
    assert [loop[0],loop[-1]] == c["xyz"][14:17:2]
    assert [11,22] in b["contacts"] and [15,17] in c["contacts"]
    steps = [tuple(y-x for x,y in zip(u,v)) for u,v in zip(loop,loop[1:])]
    assert steps == [(1,1,0)]*5 + [(1,0,1)] + [(-1,-1,0)]*5
    assert all(squared(p,q) == 2 for p,q in combinations(hydrophobic(a), 2))
    # Split the H positions into the three levels, in chain order.
    h = hydrophobic(b)
    assert all(sum(squared(p,q)==2 for p,q in combinations(h[i:i+6], 2)) == 9
               for i in (0,6,12))
    assert all(sum(squared(p,q)==2 for p in h[i:i+6] for q in h[i+6:i+12]) == 13
               for i in (0,6))
    edges = {tuple(sorted((tuple(p),tuple(q)))) for p,q in zip(b["xyz"],b["xyz"][1:])
             if p in h and q in h}
    def contacts(f):
        pts = f["xyz"]
        return {tuple(sorted((tuple(pts[i-1]),tuple(pts[j-1])))) for i,j in f["contacts"]}
    assert len(edges) == 9
    assert contacts(b).isdisjoint(edges) and contacts(b) | edges == contacts(c)
    assert {tuple(sorted((tuple(c["xyz"][i-1]), tuple(c["xyz"][j-1]))))
            for i,j in highlighted(c)} == edges


def highlighted(fold):
    """Contacts to mark with broken lines in the printed plate."""
    if fold["panel"] == "A":
        return fold["contacts"]
    if fold["panel"] == "B":
        return []
    return [[i,i+2] for i in range(1,35,4)]


def solve():
    sys.path.insert(0, str(HERE.parent))
    import three_quarters
    from walk_checks import audit
    from fold import score
    folds = []
    for panel, word in zip("ABC", WORDS):
        path = three_quarters.solve(word)
        raw = [(x+y,y+z,x+z) for x,y,z in path]
        xyz = [[a-b for a,b in zip(p,raw[0])] for p in raw]
        contacts = contact_pairs(word, xyz)
        assert len(contacts) == audit(word,path) == score(word,path)
        folds.append(dict(panel=panel,word=word,xyz=xyz,contacts=contacts))
    return folds


def load():
    folds = json.loads(DATA.read_text())
    validate(folds)
    assert json.loads(VIEWER.read_text().split('<script id="data" type="application/json">')[1].split("</script>")[0]) == folds
    return folds


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solve", action="store_true", help="compare to fresh HP3D solver output")
    parser.add_argument("--write", action="store_true", help="regenerate folds.json using HP3D")
    args = parser.parse_args()
    if args.write:
        data = solve()
        validate(data)
        DATA.write_text("[\n" + ",\n".join(json.dumps(f) for f in data) + "\n]\n")
        prefix,rest = VIEWER.read_text().split('<script id="data" type="application/json">')
        suffix = rest.split("</script>",1)[1]
        VIEWER.write_text(prefix + '<script id="data" type="application/json">\n'
                          + DATA.read_text() + "</script>" + suffix)
    else:
        saved = load()
        if args.solve:
            assert saved == solve()
            print("Three walks match three_quarters.solve exactly")
