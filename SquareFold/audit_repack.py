"""Independent nested search, physical claims and repacking bounds for S84."""
from itertools import product
from random import Random
from collections import Counter
from functools import lru_cache

from audit_swing import verify, stats
from repack import search
from capacity import match_tokens
from swing import schedule


def permitted(x,y,prevx,prevy):
    if min(len(x),len(y))==1:
        return max(len(x),len(y))==2 and (x[-1]-x[0]==2 or y[0]-y[-1]==2)
    d,e = x[0]-prevx,prevy-y[0]
    if d==2 and e>2:
        return y[0]-y[1]==2
    if e==2 and d>2:
        return x[1]-x[0]==2
    return True


def exact(word,joined):
    n = len(word) if joined else len(word)+4+len(word)%2
    h = [k for k,s in enumerate(word) if s=="H"]
    sites = h+[i+n for i in h]

    @lru_cache(None)
    def nested(lo,hi):
        top = 0
        for a in sites:
            if a<lo or a>hi-3:
                continue
            for b in sites:
                if b>hi or b-a<3 or (b-a)%2==0:
                    continue
                for c in sites:
                    if c<a or c>b-3 or (c-a)%2:
                        continue
                    for d in sites:
                        if d<c+3 or d>b or (b-d)%2:
                            continue
                        x = (a,c) if c!=a else (a,)
                        y = (b,d) if d!=b else (b,)
                        if permitted(x,y,lo-2,hi+2):
                            top = max(top,min(len(x),len(y))+nested(c+2,d-2))
        return top

    # At the opening neither incoming gap is short.
    @lru_cache(None)
    def opened(i):
        top = 0
        for j in sites:
            if j<i+3 or j>i+n-3 or (j-i)%2==0:
                continue
            for p in sites:
                if p<i or p>j-3 or (p-i)%2:
                    continue
                for q in sites:
                    if q<p+3 or q>j or (j-q)%2:
                        continue
                    x = (i,p) if p!=i else (i,)
                    y = (j,q) if q!=j else (j,)
                    if permitted(x,y,i-4,j+4):
                        top = max(top,min(len(x),len(y))+nested(p+2,q-2))
        return top
    return max((opened(i) for i in h),default=0)


def check(word,joined=False,brute=False):
    k,plan = search(word,joined)
    if brute:
        assert k==exact(word,joined),(word,k,plan)
        counts["exact"] += 1
    if not plan:
        assert k==0
        return k
    n = len(word) if joined else len(word)+4+len(word)%2
    offset = plan[0][0][0]
    p,q = -4,n+1
    val = 0
    for a,b in plan:
        x,y = [tuple((i-offset)%n for i in t) for t in (a,b)]
        assert x[0]>=p+2 and y[0]<=q-2 and y[-1]-x[-1]>=3
        assert (y[0]-x[0])%2 and all(word[i]=="H" for i in a+b)
        if len(a)>1:
            assert x[-1]>x[0] and (x[-1]-x[0])%2==0
        if len(b)>1:
            assert y[-1]<y[0] and (y[0]-y[-1])%2==0
        assert permitted(x,y,p,q),(word,k,plan,p,q,x,y)
        val += min(len(a),len(b))
        p,q = x[-1],y[-1]
    assert val==k
    verify(word,joined,plan,required=3*k)
    return k


def literal(rng):
    # Every legal label pair, including arbitrarily long internal gaps.
    for _ in range(450):
        plan = []
        p,q = -3,-3
        for t in range(rng.randint(2,22)):
            turn = not t or rng.random()<.3
            while True:
                def arm(a):
                    d = 3 if not t else rng.choice((3,5,11)) if turn else rng.choice((2,4,6,10))
                    r = rng.choice((0,2,2,4,8))
                    return (a+d,a+d+r) if r else (a+d,)
                x,y = arm(p),arm(q)
                if permitted(x,tuple(-i for i in y),p,-q):
                    break
            plan.append((x,y))
            p,q = x[-1],y[-1]
        # Draw on an unpadded circle with a deliberately empty closing arc.
        n = p+q+6
        assert n%2==0
        pairs = [(x,tuple(n-3-i for i in y)) for x,y in plan]
        used = {i for pair in pairs for unit in pair for i in unit}
        word = ''.join('H' if i in used or i==n-1 or rng.random()<.22 else 'P' for i in range(n))
        verify(word,True,pairs,required=3*sum(min(len(x),len(y)) for x,y in pairs))
        counts["literal"] += 1


def families(rng):
    for mode in (0,1):
        for t in range(160):
            stream = [i for i in (0,1) for _ in range(rng.randint(3,12))]
            rng.shuffle(stream)
            h,marks = [],[]
            for color in stream:
                j = color if not h else h[-1]+(rng.choice((4,6)) if h[-1]%2==color
                                              else rng.choice((3,5)))
                marks.append(j)
                h.append(j)
                if mode:
                    h.append(j+rng.choice((2,4,6)))
                elif not color:
                    h.append(j+2)
                else:
                    for _ in range(rng.randint(0,3)):
                        h.append(h[-1]+rng.choice((2,4)))
            s = set(h)
            word = ''.join('H' if i in s or rng.random()<.12 else 'P' for i in range(1+h[-1]))
            tokens = marks if mode else h
            bound = (mode+1)*len(match_tokens(tokens))
            k = check(word)
            assert k>=bound,(word,h,k,bound)
            counts["two sided" if mode else "one sided"] += 1


def boundary():
    # Each proposed extension would require six contacts. This is an
    # obstruction to the current scheduler only, with its listed gains.
    for a,b in [([(0,2),(4,6)],[(31,27),(23,19)]),
                ([(0,2),(4,8)],[(31,27),(23,19)]),
                ([(0,),(4,6),(10,)],[(31,),(27,23),(19,)])]:
        assert schedule(list(zip(a,b)),36,required=0)[0]==5


if __name__=="__main__":
    boundary()
    rng = Random(840118)
    counts = Counter()
    for n in range(1,11):
        for s in product("HP",repeat=n):
            w = ''.join(s)
            check(w,False,True)
            if len(w)>=6 and n%2==0 and w[0]==w[-1]=='H':
                check(w,True,True)
    for _ in range(200):
        check(''.join(rng.choices("HP",k=rng.randint(11,17))),False,True)
    for _ in range(110):
        check("H"+''.join(rng.choices("HP",k=2*rng.randint(5,40)))+"H",True)
    literal(rng)
    families(rng)
    print(dict(counts))
    print(dict(stats))
