"""Create the two vector figures for the paper. Run with the supplement on PYTHONPATH."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from direct_fold import fold
from inserts import rows
from strip import score, path, zig, mirror

here=Path(__file__).resolve().parent
ink="#183144"
slate="#425969"
light="#D8E2E7"
green="#006B65"
orange="#BF431F"
white="#FFFFFF"
pale="#E1F2EF"

def page(name,w,h):
    c=Canvas(str(here/(name+".pdf")),pagesize=(w,h),invariant=1)
    c.setTitle("Square-lattice HP folding")
    c.setAuthor("")
    c.setLineCap(1)
    c.setLineJoin(1)
    return c

def label(c,x,y,text,size=10,color=ink,align="center",font="Helvetica"):
    c.setFillColor(HexColor(color))
    c.setFont(font,size)
    {"center":c.drawCentredString,"left":c.drawString,"right":c.drawRightString}[align](x,y,str(text))

def line(c,a,b,color=ink,width=1.5,dashed=False):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(width)
    c.setDash([3,2.6] if dashed else [])
    c.line(*a,*b)
    c.setDash([])

def dot(c,pt,h=True,number=None):
    r=(7.7 if h else 6.6) if number is not None else (4.4 if h else 2.3)
    c.setFillColor(HexColor(ink if h else white))
    c.setStrokeColor(HexColor(ink if h else slate))
    c.setLineWidth(1.2)
    c.circle(*pt,r,fill=1,stroke=1)
    if number is not None:
        label(c,pt[0],pt[1]-2.8,number,8.1,white if h else slate,font="Helvetica-Bold" if h else "Helvetica")

def example():
    word="HHPHPHHPPHHPHPHPHHHPPH"
    v=fold(word)
    assert score(word,v)==10
    c=page("example",455,179)
    label(c,8,163,"(a)   A fold with ten contacts",10.7,ink,"left","Helvetica-Bold")
    label(c,258,163,"(b)   The ten product cuts",10.7,ink,"left","Helvetica-Bold")
    points=[(19+28*(y+1),136-28*x) for x,y in v]
    for i,a in enumerate(points):
        for j,b in enumerate(points[:i]):
            if sum(abs(a[k]-b[k]) for k in (0,1))!=28:
                continue
            if i==j+1:
                line(c,a,b,ink,2.15)
            elif word[i]==word[j]=="H":
                line(c,a,b,orange,2.2,True)
    for i,a in enumerate(points):
        dot(c,a,word[i]=="H",i)
    X,Y,gaps=rows(word,0)
    assert len(X)==len(Y)==5
    ring=sorted(X+Y)
    table={}
    for k in range(10):
        rot=ring[k:]+ring[:k]
        left=[g for g in rot[:5] if g in X]
        right=[g for g in reversed(rot[5:]) if g in Y]
        for g,h in zip(left,right,strict=True):
            assert (g,h) not in table
            table[g,h]=k
    assert len(table)==25
    unit=lambda g: ",".join(map(str,g))
    for j,h in enumerate(Y):
        label(c,306+29*j,137,unit(h),8.8,green if gaps[h] else slate,font="Helvetica-Bold")
    for i,g in enumerate(X):
        y=119-21*i
        label(c,285,y-3,unit(g),8.8,green if gaps[g] else slate,"right","Helvetica-Bold")
        for j,h in enumerate(Y):
            x=306+29*j
            active=bool(gaps[g] and gaps[h])
            c.setFillColor(HexColor(pale if active else "#F4F6F7"))
            c.rect(x-13.8,y-9.75,27.6,19.5,fill=1,stroke=0)
            label(c,x,y-3.3,table[g,h],10.2,green if active else ink,font="Helvetica-Bold" if active else "Helvetica")
    line(c,(235,22),(235,146),light,0.8)
    dot(c,(17,4.7))
    label(c,26,1.7,"H",9,ink,"left")
    dot(c,(52,4.7),False)
    label(c,60,1.7,"P",9,ink,"left")
    line(c,(84,4.7),(100,4.7))
    label(c,106,1.7,"chain",9,ink,"left")
    line(c,(153,4.7),(169,4.7),orange,2,True)
    label(c,175,1.7,"contact",9,ink,"left")
    label(c,355,1.7,"Shading marks the two insertions.",9,green)
    c.showPage()
    c.save()

def moves():
    c=page("moves",455,138)
    for k,title in enumerate(("Switch","Slide","Two hooks")):
        label(c,75+152*k,125,"("+chr(97+k)+")   "+title,10.5,ink,font="Helvetica-Bold")
    a=[(0,0)]+path((0,0),(-2,0),(-2,1),(0,1))
    b=[(1,0)]+mirror(a[1:])
    z=zig(4,4)
    h=[(0,0)]+path((0,0),(-1,0),(-1,1),(0,1),(0,2),(-1,2),(-1,3),(0,3),(0,4))
    panels=[(a,b,[((0,0),(0,1)),((1,0),(1,1))]),
            ([(0,0)]+z.left,[(1,0)]+z.right,[((1,0),(1,1))]),
            (h,[(1,0)]+mirror(h[1:]),[((0,0),(0,1)),((1,0),(1,1)),((0,1),(1,1))])]
    for i,(A,B,bonus) in enumerate(panels):
        cell=21
        cx,cy=75+152*i,67
        dx=(min(x for x,y in A+B)+max(x for x,y in A+B))/2
        dy=max(y for x,y in A+B)/2
        xy=lambda a:(cx+(a[0]-dx)*cell,cy+(a[1]-dy)*cell)
        assert len(set(A+B))==len(A)+len(B)
        for a,b in [(A[0],B[0]),(A[-1],B[-1])]:
            line(c,xy(a),xy(b),green,1.9,True)
        for a,b in bonus:
            assert sum(abs(x-y) for x,y in zip(a,b))==1
            line(c,xy(a),xy(b),orange,2.0,True)
        for arm in (A,B):
            for a,b in zip(arm,arm[1:]):
                line(c,xy(a),xy(b),ink,1.7)
            for t,a in enumerate(arm):
                dot(c,xy(a),t in (0,len(arm)-1) or (i==2 and t==3))
        label(c,cx,3,("%d extra contact"%len(bonus))+("s" if len(bonus)>1 else ""),9.5,orange)
    for x in (151,303):
        line(c,(x,22),(x,111),light,.8)
    c.showPage()
    c.save()

if __name__=="__main__":
    example()
    moves()
