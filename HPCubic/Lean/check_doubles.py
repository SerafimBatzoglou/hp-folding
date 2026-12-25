"""End-to-end check, with no Python-supplied path data. Cross all
minimum/long gap patterns, travel directions, shifts and height parities."""
from collections import Counter
from itertools import accumulate, product
import os
import subprocess

from check_dock import HERE, turn_contacts, samples
from check_spans import audit


def cases():
    for gaps in product((2,4), repeat=6):
        for h,reserve,down,moved in product((4,5), (False,True), (False,True), (False,True)):
            x, y = gaps[:2], gaps[2:]
            if h%2:
                x, y = x[::-1], y[::-1]
            u = list(accumulate([2,2]+[2]*((h-1)//2)+list(x)+[2]*(h//2-1)))
            v = list(accumulate([2]*(h//2-1)+list(y)+[2]*((h-1)//2),
                                initial=u[-1]+(1 if reserve else 3)))
            if reserve:
                v.append(v[-1]+2)
            else:
                v.insert(0,v[0]-2)
            yield h,u,v,v[-1]+(1 if reserve else 3),down,moved,gaps
    for h,u,v,d in samples():
        yield h,u,v,d,False,False,None


def check(case,line):
    h,u,v,d,down,moved,original = case
    assert len(u) == h+2 and len(v) == h+4
    vals = list(map(int,line.split()))
    assert len(vals) == 3*(d+1)
    pts = list(zip(*(iter(vals),)*3))
    reserve = v[-1] == d-1
    a,b = u[1:], v[:-1] if reserve else v[1:]
    def norm(t,i,k):
        part = t[i:i+k+1]
        return part[::-1] if h%2 else part
    first,second = norm(a,(h-1)//2,2),norm(b,h//2-1,4)
    gaps = tuple(abs(i-j) for part in (first,second) for i,j in zip(part,part[1:]))
    assert original is None or original == gaps
    row = turn_contacts.choice(gaps)+1 or 7
    fee = a[-1]+1 == b[0]
    audit(pts,a,v if fee else b,d,3*h,down,True,moved)
    # Look up both fresh contacts at original absolute H times.
    pairs = {6:((1,1),(2,3)),7:((1,0),(1,3))}.get(row,((1,0),(1,1)))
    for i,j in pairs:
        assert first[i]+1 < second[j]
        assert sum(abs(x-y) for x,y in zip(pts[first[i]],pts[second[j]])) == 1
    ref,_ = turn_contacts.draw(0,0,d,u,v,down,moved)
    if row != 7:
        assert pts == ref
    return row, fee, pts == ref


def run():
    tests = list(cases())
    data = ''.join(' '.join(map(str,(int(a),int(b),d,h,*u,*v)))+'\n'
                   for h,u,v,d,a,b,_ in tests)
    result = subprocess.run(['lake','env','lean','-j2','--run','CheckDoubles.lean'],
                            cwd=HERE, env={**os.environ,'LEAN_NUM_THREADS':'2'},
                            input=data, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stdout[-600:]+result.stderr[-600:])
    counts = [check(c,l) for c,l in zip(tests,result.stdout.splitlines(),strict=True)]
    rows = Counter(r for r,_,_ in counts)
    assert len(rows) == 7
    print(f'{len(tests)} doubles, {sum(c[3]+1 for c in tests)} sites, '
          f'{sum(f for _,f,_ in counts)} covalent links, '
          f'{sum(3*c[0] for c in tests)} required contacts')
    print('Row counts', sorted(rows.items()))
    print('Original paths matched', sum(m for _,_,m in counts),
          'of which row 7',sum(m and r==7 for r,_,m in counts))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('the regression requires assertions')
    run()
