"""Stage 13. Two ends of the chain ascend independently, then meet in a cap."""
from functools import cache
from terraces import catalogue, embed, matrix
from fold import split, gap, move, diff, wide, score
from optimal_stack import best_fold

TARGETS=((670,-67,200),(331,-15,100))


@cache
def choices(flags):
    return [(j,k,flags&((1<<(k-1))-1),(flags&((1<<k)-1)).bit_count())
            for j,(key,d) in enumerate(catalogue()) for k in (3+key.bit_count(),)
            if (flags&((1<<(k-1))-1)) in d]


def policy(runs,upper,target):
    """Optimize the worst prefix payment on this particular input."""
    a,b,c=target[:3]
    end_credit=target[3] if len(target)==4 else 0
    h=len(runs)+1
    n=len(catalogue())
    weights=[[[x*c for x in row] for row in matrix(ph,upper)] for ph in range(2)]
    # Stop at fewer than 12 H's, since the construction stops much earlier.
    cost=[[[0]*n for _ in range(2)] for _ in range(13)]
    plan=[None]*h
    flags=0
    for i in range(h-1,-1,-1):
        flags=((flags<<1)&8191) | int(i<h-1 and runs[i]>0)
        if h-i<12:
            continue
        plan[i]=[]
        for ph in range(2):
            best=[-10**7]*n
            act=[None]*n
            for j,k,x,g in choices(flags&4095):
                base=(c-b)*g-a*k+cost[(i+k)%13][1-ph][j]
                base+=end_credit*(flags&~(flags>>1)&((1<<k)-1)).bit_count()
                for p,inc in enumerate(weights[ph][j]):
                    v=base+inc
                    if v>best[p]:
                        best[p]=v
                        act[p]=(j,k,x)
            plan[i].append(act)
            cost[i%13][ph]=[min(0,t) for t in best]
    return plan


def vertical(p,d):
    # Ordered from lower z to higher z.
    u=(d,0,0)
    a=move(p,u)
    b=move(a,(0,0,1))
    return (a if d>0 else b,a,b,u)


def reverse(spec):
    if spec is None:
        return None
    one,a,b,u=spec
    return one,b,a,u


def invert(path,specs):
    return path[::-1],[reverse(s) for s in specs[::-1]]


def side(j,flags,z,upper):
    path,exits=catalogue()[j][1][flags]
    f=lambda p:embed(p,z%2,upper,z)
    specs=[None if s is None else (f(s[0]),f(s[1]),f(s[2]),diff(f(s[3]),f((0,0))))
           for s in exits]
    return [f(p) for p in path],specs


def rows(n,z,x,d):
    # Walk one row forwards and the other backwards in a local frame.
    def f(i,y):
        return (x+d*i,y if d>0 else 1-y,z)
    def lane(i):
        left=2*i
        return f(i+1, -1),f(left,-1),f(left+1,-1),(0,-d,0)
    def upper(i):
        left=2*i-1
        return f(i,2),f(left+1,2),f(left,2),(0,d,0)
    a=(n+1)//2-1
    b=n//2-1
    path=[f(i,0) for i in range(a+1)]+[f(i,1) for i in range(b,-1,-1)]
    if a==b:
        turn=(f(a+1,0),f(a+1,0),f(a+1,1),(d,0,0))
    else:
        turn=(f(a,1),f(a,1),f(a-1,2),(0,d,0))
    specs=[lane(i) for i in range(a)]+[turn]+[upper(i) for i in range(b-1,-1,-1)]
    return (path,specs) if d>0 else invert(path,specs)


def cap(t,z,x=None,d=None):
    if d is None:
        d=1 if z%2==0 else -1
        x=0 if d==1 else 2
    if t<=6:
        assert t>=2
        return rows(t,z,x,d)
    w=2 if t==7 else 3
    p,s=rows(2*w,z,x,d)
    q,r=cap(t-2*w,z+1,x+(w-1)*d,-d)
    return (p[:w]+q+p[w:],
            s[:w-1]+[vertical(p[w-1],d)]+r+[reverse(vertical(p[w],d))]+s[w:])


def joint_plan(runs,target,finish=None):
    h=len(runs)+1
    if h<=25:
        return cap(h,0)
    plans=[policy(runs,0,target),policy(runs[::-1],1,target)]
    paths=[[],[]]
    detours=[[],[]]
    prev=[0,0]
    z=0
    while h-sum(map(len,paths))>=26:
        for u in (0,1):
            p,r=paths[u],detours[u]
            j,k,x=plans[u][len(p)][z%2][prev[u]]
            if p:
                r.append(vertical(p[-1],1 if z%2 else -1))
            q,s=side(j,x,z,u)
            assert len(q)==k
            p.extend(q)
            r.extend(s)
            prev[u]=j
        z+=1
    t=h-sum(map(len,paths))
    if finish is None:
        q,s=cap(t,z)
    else:
        i=len(paths[0])
        q,s=finish(t,z,runs[i:i+t-1])
    for u in (0,1):
        detours[u].append(vertical(paths[u][-1],1 if z%2 else -1))
    back,returning=invert(paths[1],detours[1])
    return paths[0]+q+back,detours[0]+s+returning


def expand(p,specs,runs):
    assert len(p)-1==len(specs)==len(runs)
    walk=[p[0]]
    for q,s,m in zip(p[1:],specs,runs):
        if m:
            walk.extend(gap(m,*s))
        walk.append(q)
    return walk


def two_ends(s,target=TARGETS[0],finish=None):
    lead,runs,tail=split(s)
    if not runs:
        return [(i,0,0) for i in range(len(s))]
    path,r=joint_plan(runs,target,finish)
    return ([(0,0,z) for z in range(-lead,0)]+expand(path,r,runs)+
            [(0,1,-i-1) for i in range(tail)])


def solve(s):
    return max([best_fold(s),wide(s,lambda *_:'XYZ')]+[two_ends(s,t) for t in TARGETS],
               key=lambda w:score(s,w))


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)
