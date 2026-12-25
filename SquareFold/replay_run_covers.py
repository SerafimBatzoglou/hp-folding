"""Independently check the S118 trees. Only exact Python integers are used."""
from functools import cache
import sys


def verify(k, stream):
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    p,q,t,c,d = {4:(5,9,20,22,15), 5:(3,6,13,3,2)}[k]
    n = 2*k
    # A tuple represents sum_i row[i] * length[i] <= row[-1].
    goal = (p,q)*k
    rows = [None]
    for i in range(n):
        rows.append(tuple(-int(i==j) for j in range(n)) + (0,))
    for i in range(n):
        rows.append(tuple(int(i==j) for j in range(n)) + (1,))
    rows.extend([(-1,1)*k + (0,), (d,-c)*k + (0,)])
    # Rotate to a largest even run and choose the reflection with x1 >= x_{n-1}.
    for i in range(2,n,2):
        rows.append(tuple(int(j==i)-int(j==0) for j in range(n)) + (0,))
    rows.append(tuple(int(j==n-1)-int(j==1) for j in range(n)) + (0,))

    @cache
    def alternatives(start, code):
        assert 0 <= start < n and 0 <= code < 3**(k-1)
        # Read the encoded path. Each edge goes across a nested interval.
        edges = []
        offset = 0
        for width in range(n,0,-2):
            i = (start+offset)%n
            j = (i+width-1)%n
            edges.append((1<<i) | (1<<j))
            if width>2:
                digit = code // 3**(width//2-2) % 3
                offset += digit
        # Enumerate all subsets from scratch. Minimality can be checked
        # by removing one vertex since the family of covers is increasing.
        covers = {m for m in range(1<<n) if all(m & e for e in edges)}
        result = []
        for m in sorted(covers):
            if any(m ^ (1<<j) in covers for j in range(n) if m>>j & 1):
                continue
            up = tuple((m>>j)&1 for j in range(n)) + (1,)
            result.append((up,tuple(-x for x in up)))
        assert result
        return result

    counts = [0,0,0]
    def leaf(line):
        # Check the proposed nonnegative combination of *original* rows.
        mult,*data = map(int,line.split())
        assert mult>=0 and data and len(data)%2==0
        acc = [0]*(n+1)
        for pos in range(0,len(data),2):
            idx,weight = data[pos],data[pos+1]
            assert 0<idx<len(rows) and weight>0
            for j,w in enumerate(rows[idx]):
                acc[j] += weight*w
        assert acc[:-1] == [mult*x for x in goal]
        if mult:
            assert acc[-1] <= mult*t
            counts[1] += 1
        else:
            assert acc[-1] < 0
            counts[2] += 1

    def visit():
        line = next(stream)
        if not line.startswith(b"-1 "):
            leaf(line)
            return
        counts[0] += 1
        _,start,code = map(int,line.split())
        choices = alternatives(start,code)
        base = len(rows)
        for idx,(up,down) in enumerate(choices):
            rows.append(up)
            visit()
            rows.pop()
            if idx+1==len(choices):
                break
            assert next(stream)==b"-2\n"
            rows.append(down)
            line = next(stream)
            if line!=b"-3\n":
                leaf(line)
                break
        del rows[base:]

    visit()
    assert next(stream,None) is None
    return tuple(counts)


if __name__=="__main__":
    r = int(sys.argv[1])
    s,u,e = verify(r,sys.stdin.buffer)
    print(r, "runs", s, "splits", u, "upper bounds", e, "contradictions")
