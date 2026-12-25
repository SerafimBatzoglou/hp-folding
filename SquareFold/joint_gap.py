"""S115. Two consecutive X singles against four closely spaced Y sites."""
from bilateral import draw
from hook_pairs import hooked_arm
from pivot import step
from spaced_gap import moves, offsets, plans as earlier
from strip import link, mirror, path
from swing import schedule


def routes(f,d,e,r,kind):
    """The recorded Y partner is y3. The fourth is two steps farther."""
    _,form,second,offset = kind.split("/")
    c,z = int(second),int(offset)
    d,w = d-c,e-4-z
    assert min(d,c)>=4 and d%2==c%2==0 and r==2
    assert z>=5 and w>=3 and w%2==z%2==1
    t = c//2
    if f==4:
        assert form=="up"
        a,b = (z-1)//2,2+(w-1)//2
        x = path((0,0),(-d//2,0),(-d//2,1),(-1,1),(-1,2),
                 (-t,2),(-t,3),(-2,3),(-2,4))
        y = path((0,1),(0,2),(a,2),(a,3),(2,3),(2,4),(b,4),
                 (b,5),(1,5),(1,4),(-1,4),(-1,5),(-2,5))
        return x,y
    assert f<4
    x = link(d,4,0).left
    if form=="flat":
        a,b = (z+1)//2,3+(w-1)//2
        x += path((0,4),(-t,4),(-t,5),(-1,5))
        y = path((1,0),(1,1),(a,1),(a,2),(3,2),(3,3),(b,3),
                 (b,4),(2,4),(2,3),(1,3),(1,5),(0,5))
        return x,y
    assert form=="up"
    y = mirror(hooked_arm(z+w,z,True))+[(1,5),(0,5)]
    u,v,_,_ = step("V",c,2,2)
    return x+[(i,j+4) for i,j in u],y+[(i,j+4) for i,j in v]


def shape(first,second,n):
    (a,b),(c,d) = first,second
    return (len(a)==len(c)==1 and len(b)==len(d)==2
            and (b[-1]-d[0])%n==2 and (c[0]-a[0])%n>=4)


def joint(w):
    loc = offsets(w,1)
    n = len(loc)
    def generate(before,first,second):
        if not shape(first,second,n):
            return
        (a,b),(c,d) = first,second
        gap = (c[0]-a[0])%n
        for (f,(i,_),(j,_)),(v,t) in before.items():
            dx,dy = (a[0]-i)%n,(j-b[0])%n
            if f>=5 or dx<4 or dx%2 or dy%2:
                continue
            z = 2+loc[(j-2)%n]
            if z>dy-3:
                continue
            for out in ((4,) if f==4 else (4,0)):
                form = "up" if out==4 else "flat"
                move = (1,c[0],d[0],d[1],f"joint/{form}/{gap}/{z}",out)
                yield (out,(c[0],()),(d[1],())),v+5,(t,move)
    return generate


def bonuses(pairs,p,loc):
    """Only the extra marks, disjoint from those of S112 and S114."""
    n = len(loc)
    for i in range(1,len(pairs)-1):
        a,b = pairs[i-1]
        c,d = pairs[i]
        if (a[0]%2==p and (c[0]-a[-1])%n==4 and shape(pairs[i],pairs[i+1],n)
            and 5<=loc[b[-1]]<=(b[-1]-d[0])%n-3
            and (i+2==len(pairs) or pairs[i+2][0][0]%2==p)):
            yield i


def plans(w,p):
    loc = offsets(w,1)
    for v,h,pairs in earlier(w,p):
        price = h+sum(1 for _ in bonuses(pairs,p,loc))
        yield v+price//2-h//2,price,pairs


def candidate(word):
    goal,h,ls,back = max(((v,h,ls,i) for i,w in enumerate((word,word[::-1]))
                          for p in (0,1) for v,h,ls in plans(w,p)),
                         key=lambda t:t[0],default=(0,0,[],0))
    if not ls:
        return [(i,0) for i in range(len(word))]
    w = word[::-1] if back else word
    n = len(w)+4+len(w)%2
    _,steps = schedule(ls,n,required=h-1,positioned=moves(w),joint=joint(w))
    walk = draw(w,steps)
    return walk[::-1] if back else walk
