"""S128. Grow exceptional circles and check the singleton replacements."""
from functools import lru_cache
from math import comb, gcd
from pathlib import Path


def canonical(s):
    return min(s[i:]+s[:i] for i in range(len(s)))


def fourteen(s):
    # Bit i denotes an interval beginning at position i (low bit first).
    n = len(s)
    letters = sum((c=="X")<<i for i,c in enumerate(s))
    mask = (1<<n)-1
    row = [mask]+[0]*14
    prev = row
    def next_start(x):
        return (x>>1)|((x&1)<<(n-1))
    end = letters
    for length in range(2,n+1):
        end = next_start(end)
        opposite = letters^end
        new = [mask]+[0]*14
        for j in range(1,min(14,length//2)+1):
            new[j] = row[j]|next_start(row[j])|(opposite&next_start(prev[j-1]))
        if new[14]:
            return True
        prev,row = row,new
    return False


def grow(rows,c):
    return {t for t in {canonical(w[:i]+c+w[i:]) for w in rows for i in range(len(w))}
            if not fourteen(t)}


def replace(s):
    # The deleted Y unit may itself be the singleton.
    @lru_cache(None)
    def linear(w):
        if len(w)<2:
            return 0
        v = max(linear(w[1:]),linear(w[:-1]))
        if w[0]*w[-1]<0:
            v = max(v,linear(w[1:-1])+2-w[0]*w[-1])
        return v
    values = []
    for i,c in enumerate(s):
        if c!="Y" or s[i-1]!="X" or s[(i+1)%len(s)]!="X":
            continue
        for j,b in enumerate(s):
            if b!="Y":
                continue
            for d in (-1,0,1):
                row = [1 if x=="X" else -2 for x in s]
                row[j] = -1
                if d:
                    row[(i+d)%len(s)] = 2
                    row.pop(i)
                else:
                    row[i] = 1
                w = tuple(row)
                values.append(max(linear(w[k:]+w[:k]) for k in range(len(w))))
    linear.cache_clear()
    assert len(values)>=5*3*19 and min(values)>=54
    return len(values),min(values)


def verify():
    counts = []
    for r in range(1,19):
        fixed = sum(comb(18*gcd(i,r)//r-1,gcd(i,r)-1)
                    for i in range(r) if 18*gcd(i,r)%r==0)
        counts.append(fixed//r*comb(17,r-1))
    assert sum(counts)==252594128
    log = Path(".scratch/centers.log").read_text().splitlines()
    assert [int(s.split()[-1]) for s in log[:-1]]==counts
    assert log[-1]=="Total "+str(sum(counts))
    seed = Path(".scratch/centers.words").read_text().splitlines()
    assert all(len(w)==36 and w.count('X')==w.count('Y')==18 for w in seed)
    base = {canonical(w) for w in seed}
    assert len(seed)==4127
    print("base words and orbits",len(seed),len(base),flush=True)
    left = grow(base,'X')
    assert all(sum(c=='Y' and w[i-1]=='X' for i,c in enumerate(w))<=8 for w in left)
    mid = grow(left,'X')
    assert not grow(mid,'X')
    print("19,18 and 20,18",len(left),len(mid),flush=True)
    equal = grow(left,'Y')
    assert not grow(mid,'Y')
    assert len(equal)==2
    for s in sorted(equal):
        print(s,replace(s))
    print("21,18 and 20,19 both empty")


if __name__=="__main__":
    verify()
