"""S116. Joint drawings across an arbitrary even gap between the Y doubles."""
from bilateral import draw
from hook_pairs import hooked_arm
from pivot import step
from strip import link, mirror, path
from swing import schedule
import joint_gap
import spaced_gap


def right(z,w,g):
    """Vertical start. The horizontal flat output uses a translation of this path."""
    if z>g:
        k = g if z>=g+3 else g-2
        a,b = (z+k-3)//2,k+(w-1)//2
        y = path((0,1),(0,2),(a,2),(a,3),(k,3),(k,4),
                 (b,4),(b,5),(k-1,5),(k-1,4))
        if k==g:
            y += path(y[-1],(-1,4))
        else:
            y += path(y[-1],(k-1,3),(0,3),(0,4),(-1,4))
        return y+[(-1,5),(-2,5)]
    a = z-2
    b,c = a+(w-1)//2,a+(g-z-1)//2
    return path((0,1),(0,2),(a-1,2),(a-1,3),(a,3),(a,2),
                (b,2),(b,3),(a+1,3),(a+1,4),(a,4),(a,5),
                (c,5),(c,6),(1,6),(1,5),(0,5),(0,6),(-1,6))


def routes(f,d,e,r,kind):
    _,form,second,offset,spacing = kind.split("/")
    l,z,g = int(second),int(offset),int(spacing)
    d,w = d-l,e-g-2-z
    assert min(d,l,g)>=4 and d%2==l%2==g%2==0 and r==2
    assert z>=5 and w>=3 and w%2==z%2==1
    t = l//2
    if f==4:
        assert form=="up"
        x = path((0,0),(-d//2,0),(-d//2,1),(-1,1),(-1,2))
        if z>g:
            x += path(x[-1],(-t,2),(-t,3),(-2,3),(-2,4))
        else:
            x += path(x[-1],(1-t,2),(1-t,3),(-1,3),(-1,5))
        return x,right(z,w,g)
    assert f<4
    if form=="flat":
        if z>g:
            a = d//2-1
            x = path((0,0),(0,1),(-a,1),(-a,2),(-1,2),
                     (-1,3),(-1-t,3),(-1-t,4),(-2,4))
        else:
            x = link(d,4,0).left+path((0,4),(-t,4),(-t,5),(-1,5))
        return x,[(i+1,j-1) for i,j in right(z,w,g)]
    assert form=="up"
    x = link(d,4,0).left
    y = mirror(hooked_arm(z+w,z,True))+[(1,5),(0,5)]
    u,v,_,_ = step("V",l,g,2)
    return x+[(i,j+4) for i,j in u],y+[(i,j+4) for i,j in v]


def shape(first,second,n):
    (a,b),(c,d) = first,second
    return (len(a)==len(c)==1 and len(b)==len(d)==2 and
            (b[-1]-d[0])%n>=4 and (b[-1]-d[0])%2==0 and (c[0]-a[0])%n>=4)


def joint(w):
    loc = spaced_gap.offsets(w,1)
    n = len(loc)
    short = joint_gap.joint(w)
    def generate(before,first,second):
        yield from short(before,first,second)
        if not shape(first,second,n):
            return
        (a,b),(c,d) = first,second
        gap,spacing = (c[0]-a[0])%n,(b[-1]-d[0])%n
        for (f,(i,_),(j,_)),(v,t) in before.items():
            dx,dy = (a[0]-i)%n,(j-b[0])%n
            if f>=5 or dx<4 or dx%2 or dy%2:
                continue
            z = 2+loc[(j-2)%n]
            if z>dy-3:
                continue
            for out in ((4,) if f==4 else (4,0)):
                form = "up" if out==4 else "flat"
                move = (1,c[0],d[0],d[1],f"wide/{form}/{gap}/{z}/{spacing}",out)
                yield (out,(c[0],()),(d[1],())),v+5,(t,move)
    return generate


def eligible(pairs,p,loc):
    n = len(loc)
    for i in range(1,len(pairs)-1):
        a,b = pairs[i-1]
        c,d = pairs[i]
        if a[0]%2!=p or c[0]%2!=p:
            continue
        if i+2<len(pairs):
            x = pairs[i+2][0][0]
            if x%2!=p or (x-pairs[i+1][0][-1])%n<4:
                continue
        if (loc[b[-1]]<=(b[-1]-d[0])%n-3 and
            (shape(pairs[i],pairs[i+1],n) or joint_gap.shape(pairs[i],pairs[i+1],n))):
            yield i


def bonuses(w,pairs,p,loc):
    """Complete set of marks. Preserve S115 and augment from left to right."""
    marks = dict(spaced_gap.bonuses(w,len(loc),p,pairs,loc))
    marks.update((i,"joint") for i in joint_gap.bonuses(pairs,p,loc))
    for i in eligible(pairs,p,loc):
        if (i in marks or i+1 in marks or marks.get(i-1)=="wide"
            or marks.get(i+2)=="single"):
            continue
        marks[i] = "wide"
    return marks


def plans(w,p):
    loc = spaced_gap.offsets(w,1)
    for v,h,pairs in spaced_gap.base(w,p):
        price = h+len(bonuses(w,pairs,p,loc))
        yield v+price//2-h//2,price,pairs


def candidate(word):
    goal,h,ls,back = max(((v,h,ls,i) for i,w in enumerate((word,word[::-1]))
                          for p in (0,1) for v,h,ls in plans(w,p)),
                         key=lambda t:t[0],default=(0,0,[],0))
    if not ls:
        return [(i,0) for i in range(len(word))]
    w = word[::-1] if back else word
    n = len(w)+4+len(w)%2
    _,steps = schedule(ls,n,required=h-1,positioned=spaced_gap.moves(w),joint=joint(w))
    walk = draw(w,steps)
    return walk[::-1] if back else walk
