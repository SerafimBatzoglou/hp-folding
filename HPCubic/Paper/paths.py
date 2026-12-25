"""Typeset a portable step dictionary. Check the extra circular skeletons.

Entries give the successive spacings between selected times. A negative minimum is fixed. The positive ones can
increase independently by twice an arbitrary natural number.
"""
from itertools import accumulate, product
from pathlib import Path
import re
import sys

from routes import ROOT, ARC, pt, occupied, adj, check_path, all_specs

KIND = dict(fixed="",vert="!",up="+",down="-",out=">",back="<")
STEP = dict(zip([(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)],"XxYyZz"))


def word(body):
    return ''.join(KIND[k]+STEP[tuple(y-x for x,y in zip(pt(p),pt(q)))]
                   for p,q,k in ARC.findall(body))


def singles():
    names = dict((k,g) for k,g,_ in all_specs())
    rows = {}
    files = [ROOT/"ElasticRows.lean",ROOT/"OctetRows.lean",*(ROOT/"Extra").glob("H*.lean")]
    for file in files:
        for name,body in re.findall(r"def (\w+) : Route :=(.*?)\n\ntheorem",file.read_text(),re.S):
            rows[name] = word(body)
    assert names.keys() == rows.keys()
    for name,spec in names.items():
        yield name, [b if e else -b for b,e in spec], rows[name]


def narrow():
    raw = (ROOT/"TrackNarrowRows.lean").read_text()
    cases = []
    for name,body,gs in re.findall(
            r"def (narrow\d+) : Route :=(.*?)\n\ntheorem [^\[]+\[([^]]+)\]",raw,re.S):
        gaps = [(int(b),int(k)) for b,k in re.findall(r"\((\d+),(\d+)\)",gs)]
        check_path(body,gaps,4,[(1,3),(2,3),(3,4),(3,5)])
        cases.append(gaps)
        yield name,[b if k else -b for b,k in gaps],word(body)
    # All tests are constant above the largest listed minimum.
    assert len(cases) == 9
    for g in product(*[range(b,10,2) for b in (3,2,3,3,2,3)]):
        i = (0 if g[5]==3 else 1 if g[3]==3 else 2 if g[2]==3 else 3 if g[1]==2
             else 4 if g[4]>2 else 5+2*(g[5]>5)+(g[0]>3))
        for v,(b,k) in zip(g,cases[i],strict=True):
            assert b < 9 and (v == b or (v > b and k))


def fixed_specs():
    # Original codes 1, J, 18 (split at second H), and * are denoted s,j,b,x.
    for number,masks,cuts,fee in [
            (92,"ssjs",[1,3],5),(94,"sbss",[1,2],6),(95,"ssbs",[1,3],6),
            (96,"jsjs",[1,3],6),(97,"sjsj",[1,2],6),
            (152,"jssjss",[2,3,4],9),(154,"xjssjs",[1,2,4],9)]:
        gaps,hot,pins = [],[0],[0]
        for i,m in enumerate(masks,1):
            if m in 'sjb':
                hot.append(sum(map(abs,gaps))+1)
            if m == 'b':
                gaps.append(3)
                hot.append(sum(map(abs,gaps)))
            gaps.append(dict(s=-2,j=4,b=3,x=2)[m])
            t = sum(map(abs,gaps))
            if i not in cuts:
                pins.append(t)
            if m in 'jb':
                hot.append(t-1)
            hot.append(t)
        yield str(number),gaps,hot,pins,fee
    # Marks are in chronological order. In each branch all marks carry H.
    for name in ['Across','Rich']:
        yield name+'0',[3,3,-2,3,3,2],[0,3,6,8,11,14,16]+[7]*(name=='Rich'),[0,6,14,16],2+(name=='Rich')
    for k,r in enumerate([-3,5]):
        d = 7+abs(r)
        for name in ['Twice','Short']:
            yield name+str(k),[-2,-2,3,r,2],[0,2,4,7,d,d+2]+([3,5] if name=='Twice' else [1]),[0,4 if name=='Twice' else 2,d,d+2],3-(name=='Short')
        c = 12+abs(r)
        yield 'Spaced'+str(k),[3,2,3,4,r,3,2],[0,3,5,8,12,c,c+3,c+5],[0,12,c+3,c+5],3
        for l,s in enumerate([-3,5]):
            g = [3,3,3,s,3,r,2]
            marks = list(accumulate(map(abs,g),initial=0))
            yield 'Trio'+str(2*k+l),g,marks,[0,marks[4],*marks[-2:]],3


def fixed():
    files = [ROOT/"TrackRibbonRows.lean",*ROOT.glob("TrackTriple*.lean")]
    bodies = {}
    for file in files:
        for name,body in re.findall(r"def (?:row|path)(\w+) \([^\n]+ : Trace :=(.*?)\n\ndef hot",file.read_text(),re.S):
            bodies[name] = body
    assert len(bodies) == 19
    for name,gaps,hot,pins,fee in fixed_specs():
        body = bodies.pop(name)
        w = len(pins)-1
        path,boxes,stretch = [(0,0,0)],[],[]
        for p,q,k in ARC.findall(body):
            p,q = pt(p),pt(q)
            assert p == path[-1]
            region = occupied(p,q,k,w)
            for box in region:
                for old in boxes:
                    assert any(b<c or d<a for (a,b),(c,d) in zip(box,old)),(name,p,q,k,box,old)
            boxes.extend(region)
            stretch.append(k!='fixed')
            path.append(q)
        assert len(path) == sum(map(abs,gaps))+1
        for i,j in enumerate(pins):
            assert path[j] == (i,i,0)
        for a,b,g in zip(accumulate(map(abs,gaps),initial=0),accumulate(map(abs,gaps)),gaps):
            assert sum(stretch[a:b]) == (g>0)
            # Immediate H's at the entrance / exit stay immediate.
            for j in hot:
                if a < j < b:
                    assert (j==a+1 and not stretch[a]) or (j==b-1 and not stretch[b-1])
        assert len(set(hot)) == len(hot)
        pairs = [(i,j) for i in hot for j in hot if i+1<j and adj(path[i],path[j])]
        assert len(pairs) >= fee, (name,pairs)
        if name.startswith(('Twice','Short','Trio')):
            assert stretch[-2:] == [True,False] and adj(path[-3],path[-2])
        yield name,gaps,word(body)
    assert not bodies


def generate():
    lines = ["# Name   successive gaps (negative = fixed, positive = minimum)   step word",
             "# Capitals are positive steps. Prefix ! means vertical extension downward.",
             "# Prefixes + and - select the two staircases. > and < select the mixed pair.",
             "# See Appendix B. Use successive positive gaps for successive adjustable edges."]
    for group in [singles,narrow,fixed]:
        for name,gaps,w in group():
            lines.append(f"{name} {','.join(map(str,gaps))} {w}")
    return '\n'.join(lines)+'\n'


if __name__ == '__main__':
    data = generate()
    out = Path(__file__).with_name("paths.txt")
    if sys.argv[1:] == ['--write']:
        out.write_text(data)
    elif data != out.read_text():
        raise SystemExit("Compact paths differ from proof data")
    else:
        print("456 step words matched. Nine narrow paths and 19 circular skeletons passed")
