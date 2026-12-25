"""Regenerate the paper's geometric illustrations with ReportLab 4."""
import math
from pathlib import Path
from reportlab.lib.colors import HexColor, white
from reportlab.pdfgen import canvas
from reportlab.pdfbase.pdfmetrics import registerFont
from reportlab.pdfbase.ttfonts import TTFont

# Subset the text fonts directly into each illustration.
registerFont(TTFont("Vera", "Vera.ttf"))
registerFont(TTFont("VeraBold", "VeraBd.ttf"))

FOLDER = Path(__file__).resolve().parent
OUT = FOLDER/'figures'
OUT.mkdir(exist_ok=True)
navy, teal, rust, pale, gray, tint = map(HexColor, [
    '#142f41', '#006b70', '#bc4922', '#e3f0ee', '#68818b', '#cedcde'])
D = [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]
W = 453

def page(filename, title, height):
    global c
    c=canvas.Canvas(str(OUT/(filename+'.pdf')), pagesize=(W,height),invariant=1,
                    initialFontName="Vera")
    c.setTitle(title)
    c.setAuthor('Triangular lattice folding')
    c.setLineCap(1)

def label(x,y,s,size=9,color=navy,bold=False):
    c.setFillColor(color)
    c.setFont('VeraBold' if bold else 'Vera',size)
    c.drawCentredString(x,y-size*.33,s)

def line(p,q,color=navy,weight=1.25,dash=False):
    c.setLineWidth(weight)
    c.setStrokeColor(color)
    if dash: c.setDash(2.3,2.4)
    c.line(*p,*q)
    c.setDash()

def dot(p,r,border,fill,width=1):
    c.setLineWidth(width)
    c.setStrokeColor(border)
    c.setFillColor(fill)
    c.circle(*p,r,stroke=1,fill=1)

def arrow(p,q,color=teal):
    line(p,q,color,1)
    a=math.atan2(q[1]-p[1],q[0]-p[0])
    for sign in (1,-1):
        b=a+sign*.4
        line((q[0]-4*math.cos(b),q[1]-4*math.sin(b)),q,color,1)

def project(xy):
    x,y=xy
    return x-y/2,y*math.sqrt(3)/2

def center(sites, x,y,step):
    u,v=zip(*map(project,sites))
    dx=x-step*(min(u)+max(u))/2
    dy=y-step*(min(v)+max(v))/2
    return lambda p: (dx+step*project(p)[0],dy+step*project(p)[1])

def shift(p,d,k=1):
    return p[0]+k*d[0],p[1]+k*d[1]

def drawing(path,hs,mid,y,step,credit):
    assert hs[0]==0 and hs[-1]==len(path)-1
    assert len(set(path))==len(path)
    assert all(shift(x,(-y[0],-y[1])) in D for x,y in zip(path,path[1:]))
    proj=center(path,mid,y,step)
    P=list(map(proj,path))
    count=0
    for i in hs:
        for j in hs:
            if i+1<j and path[j] in [shift(path[i],k) for k in D]:
                line(P[i],P[j],rust,1.6,True)
                count+=1
    assert count==credit
    for x,t in zip(P,P[1:]):
        line(x,t,navy,1.35)
    for i,p in enumerate(P):
        if i in hs:
            dot(p,6.05,navy,navy)
            label(*p,str(hs.index(i)+1),7.35,white,True)
        else:
            dot(p,3.45,teal,white,1.25)
    return P

def steps(word):
    path=[(0,0)]
    for digit in word:
        path.append(shift(path[-1],D[int(digit)]))
    return path

def example():
    page('comparison','Two folds of one word with eight H sites',169)
    for x,body,n,title in [(111,'2054515120133102004',9,'Window path'),
                           (342,'4313102055022151553',11,'Additional layout')]:
        drawing(steps(body),[0,3,6,9,12,15,17,19],x,94,28,n)
        label(x,13,f'{title}   /   {n} contacts',8.5,navy,True)
    line((226,8),(226,161),tint,.65)
    c.save()

def routes():
    page('routes','Realizing long gaps without changing their endpoints',132)
    d=D[2]
    for idx,(A,B,U,first,second,caption) in enumerate([
        ((0,0),(1,0),None,3,3,'Six sites'),
        ((0,0),(1,1),None,4,3,'Seven sites'),
        ((1,1),(0,1),(0,0),3,3,'Parallel base edge')]):
        x=(idx+.5)*151
        chain=([U] if U else [])+[shift(A,d,j) for j in range(first)]+[
            shift(B,d,j) for j in reversed(range(second))]
        assert all(shift(r,(-s[0],-s[1])) in D for r,s in zip(chain,chain[1:]))
        assert len(chain)==len(set(chain))
        proj=center(chain+[shift(a,d,k-.14) for a,k in [(A,first),(B,second)]],x,74,24)
        for a,k in [(A,first),(B,second)]:
            p=proj(a)
            q=proj(shift(a,d,k-.14))
            line(p,q,pale,10)
            arrow(p,q,teal)
        if U: line(proj(U),proj(B),rust,1.4,True)
        for p,q in zip(chain,chain[1:]):
            line(proj(p),proj(q),navy,1.6)
        for p in chain:dot(proj(p),3.55,teal,white,1.3)
        if U:
            lab=[(U,'U',0,-11),(A,'C',11,-2),(B,'V',-11,-3)]
        else:lab=[(A,'A',-8,-9),(B,'B',10,-6)]
        for p,t,dx,dy in lab:
            a,b=proj(p)
            label(a+dx,b+dy,t,9,navy,True)
        label(x,9,caption,9,navy,True)
    for x in [151,302]:line((x,5),(x,128),tint,.65)
    c.save()

def masks():
    page('window','Conservative occupancy and exact H sites',153)
    for i,mid in enumerate([108,345]):
        def P(x,y):return mid+31*(x+1),76+18*y
        for x in range(-3,2):
            for y in range(-2,3):
                a,b=P(x,y)
                if x==-3:
                    fill=tint
                elif (i==0 and ((x in [-1,0] and y>=0) or (x==-2 and y==0))) or (
                    i==1 and ((x in [-2,-1] and y>=-1) or (x==0 and y==0))):
                    fill=pale
                else:fill=white
                c.setStrokeColor(white)
                c.setFillColor(fill)
                c.rect(a-15,b-8.5,30,17,fill=1,stroke=0)
                if fill==white: dot((a,b),.55,gray,gray,.5)
                elif fill==pale and y==2:arrow((a,b-4),(a,b+5),teal)
                if y==-2:label(a,b-17,str(x).replace('-', '−'),8,gray)
        for j,s in enumerate(['≤−2','−1','0','1','≥2']):
            label(P(-3,0)[0]-28,P(0,j-2)[1],s,7.8,gray)
        for x in [-2.5,.5]:
            a,b=P(x,0)
            line((a,b-45),(a,b+45),gray,.65,True)
        H=[(-1,0),(0,0)] if i==0 else [(-2,-1),(-1,-1),(0,0)]
        if i==0:
            arrow(P(0,0),P(1,1),rust)
            x,y=P(1,1)
            label(x,y+11,'q',8.5,rust,True)
        for k,p in enumerate(H):
            dot(P(*p),5.8,navy,navy)
            label(*P(*p),str(k+1),7.35,white,True)
        label(mid,140,('After the long gap','After the zero gap')[i],9,navy,True)
        label(mid,7,('Current H at (1, 0)','Current H at (2, 1)')[i],8.4,gray)
    line((226,5),(226,147),tint,.65)
    c.save()


def show_folds():
    """Plot the three solver outputs on a common equilateral lattice."""
    from fold_examples import FOLDS, validate
    validate()
    page("folds", "Three HP strings folded by the algorithm", 545)
    c.translate(0, 7)
    shade = HexColor("#c7ede5")
    blue = HexColor("#205268")

    def text(x, y, s, size=10, color=navy, bold=False, right=False):
        c.setFillColor(color)
        c.setFont("VeraBold" if bold else "Vera", size)
        (c.drawRightString if right else c.drawString)(x, y, s)

    def key():
        y = 521
        dot((11, y), 5.4, navy, navy)
        label(11, y, "1", 6.7, white, True)
        text(21, y-2.9, "H in chain order", 8.7)
        dot((111, y), 3.7, teal, white, 1.35)
        text(121, y-2.9, "P", 8.7)
        line((152, y), (174, y), navy, 1.5)
        text(181, y-2.9, "Chain", 8.7)
        line((233, y), (255, y), rust, 1.7, True)
        text(262, y-2.9, "Contact", 8.7)
        line((328, y), (349, y), shade, 10)
        text(358, y-2.9, "Long polar gap", 8.7)

    def rotated(fold, angle):
        cs, sn = math.cos(angle), math.sin(angle)
        return [(cs*x-sn*y, sn*x+cs*y) for x, y in map(project, fold.path)]

    def panel(fold, title, top, bottom, theta, scale, xcenter=None):
        line((2, top), (451, top), tint, .65)
        text(5, top-16, title, 10.5, navy, True)
        text(448, top-16, f"{len(fold.word)} letters", 9.2, blue, right=True)
        text(448, top-32, f"{len(fold.contacts)} contacts", 9.2, rust, True, True)
        long_sites = set()
        for group in fold.long_gaps.values():
            long_sites.update(group)
        for i, kind in enumerate(fold.word):
            x = 9+7.32*i
            if i in long_sites:
                c.setFillColor(shade)
                c.rect(x-3.69, top-34, 7.38, 11, fill=1, stroke=0)
            label(x, top-28.5, kind, 8.95, navy if kind=="H" else teal, kind=="H")
        sites = rotated(fold, theta)
        xs, ys = zip(*sites)
        xmid = xcenter if xcenter is not None else (min(xs)+max(xs))/2
        ymid = (min(ys)+max(ys))/2
        P = [(W/2+scale*(x-xmid), (top-37+bottom)/2+scale*(y-ymid))
             for x, y in sites]
        assert all(8 < x < W-8 and bottom+7 < y < top-40 for x, y in P)
        for group in fold.long_gaps.values():
            for i in list(group)[1:]:
                line(P[i-1], P[i], shade, 13.8)
        hs = fold.hs
        for u, v in sorted(fold.contacts):
            line(P[hs[u-1]], P[hs[v-1]], rust, 1.7, True)
        for p, q in zip(P, P[1:]):
            line(p, q, navy, 1.5)
        for i, point in enumerate(P):
            if i in hs:
                dot(point, 7.0, navy, navy)
                label(*point, str(hs.index(i)+1), 7.6, white, True)
            else:
                dot(point, 3.7, teal, white, 1.3)

    alternating, compact, extended = FOLDS
    key()
    angle = 2*math.pi/3
    common = [x for x, _ in rotated(extended, angle)]
    mid = (max(common)+min(common))/2
    panel(alternating, "A    Alternating H and P", 505, 359, -math.pi/2, 25)
    panel(compact, "B    Three gaps of length two", 359, 212, angle, 23, mid)
    panel(extended, "C    The same gaps extended to six, five and seven", 212, 0, angle, 23, mid)
    c.save()

if __name__=='__main__':
    example()
    routes()
    masks()
    show_folds()
