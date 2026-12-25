"""Optional. Render the ten mathematical diagrams using ReportLab."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor as col
out=Path(__file__).resolve().parent/'figures'
out.mkdir(exist_ok=True)
ink='#142F46'; teal='#006963'; gold='#AB4B17'; line='#A6B6BC'; faded='#536B75'
sky='#DBE9F2'; mint='#C7E7DE'; warm='#F6D9C1'; white='#FFFFFF'
def start(name,h):
    global c
    c=canvas.Canvas(str(out/(name+'.pdf')),pagesize=(460,h),invariant=1)
    c.setAuthor('Serafim Batzoglou')
    c.setTitle(name)
    c.setLineJoin(1);c.setLineCap(1)
def label(x,y,s,size=9,color=ink,bold=False,align='center'):
    c.setFillColor(col(color));c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
    {'left':c.drawString,'center':c.drawCentredString,'right':c.drawRightString}[align](x,y,s)
def path(coords,color=ink,lw=1,dash=None):
    c.setStrokeColor(col(color));c.setLineWidth(lw);c.setDash(dash or [])
    p=c.beginPath(); p.moveTo(*coords[0])
    for v in coords[1:]:p.lineTo(*v)
    c.drawPath(p);c.setDash([])
def box(x,y,w,h,fill,edge=white,lw=.65):
    c.setLineWidth(lw);c.setFillColor(col(fill));c.setStrokeColor(col(edge))
    c.rect(x,y,w,h,stroke=1,fill=1)
def dot(x,y,r=3,color=teal,edge=white):
    c.setFillColor(col(color));c.setStrokeColor(col(edge));c.setLineWidth(.7);c.circle(x,y,r,stroke=1,fill=1)
def levels():
    start('levels',104)
    label(6,89,'Feasible prefix',10,teal,True,'left')
    label(454,89,'Possible losses',10,gold,True,'right')
    for x,x2,color in [(7,308,teal),(315,453,gold)]:
        path([(x,76),(x,81),(x2,81),(x2,76)],color,.8)
    for a,b,n in [(7,179,0),(182,308,1),(315,398,2),(401,453,3)]:
        box(a,43,b-a,28,[mint,teal,warm,warm][n])
        label((a+b)/2,54,'Level '+str(n),9,white if n==1 else ink,True)
    label(7,27,'Baseline value',9,faded,False,'left')
    path([(245,41),(245,31)],teal,.8)
    label(245,18,'Last feasible test',9,teal,True)
    label(245,6,'Recover one witness here',8.5,faded)
    path([(384,41),(384,31)],gold,.8)
    label(384,18,'Entire tail',9,gold,True)
    label(384,6,'No witness needed',8.5,faded)
    c.save()
def wells():
    start('wells',160)
    for y,yes in [(88,True),(9,False)]:
        x=86; k=.532
        label(2,y+30,'Selected' if yes else 'Unused',10,ink,True,'left')
        label(2,y+16,'Three tokens' if yes else 'One cover',9,teal if yes else gold,False,'left')
        path([(x,y),(x+688*k,y)],line,.8)
        path([(x,y+100*k),(x+688*k,y+100*k)],line,.8)
        left=x
        for j,r in enumerate([44,30,30,38,30,30,38,30,30,44]):
            box(x,y+k*(44-r),2*k*r,k*2*r,sky if r==30 else '#AFC6D8',ink,.6)
            x+=2*k*r
        for p,name in zip([148,344,540],['u','v','w']):
            label(left+k*p,y+44*k-3,name,10,ink,True)
            if yes:
                xx=left+k*(p-60)
                for r in [13,11,12,11,13]:
                    box(xx,y+k*(87-r),2*r*k,2*r*k,mint,teal,.65)
                    xx+=2*r*k
        if not yes:
            for j in range(30):box(left+k*(89+17*j),y+k*82.5,k*17,k*17,warm,gold,.5)
    c.save()
def delay():
    start('delay',138)
    label(5,124,'Delay',9,ink,True,'left')
    path([(30,120),(30,20),(449,20)],line,1)
    for v in [0,2,4]:
        yy=22+v*21
        label(22,yy-3,str(v),8.5,faded,False,'right')
        path([(31,yy),(446,yy)],line,.55,[2,3])
    path([(30,107.68),(449,107.68)],gold,1,[4,3])
    label(444,118,'Forbidden above 4.08',8.8,gold,True,'right')
    for n,x in enumerate([57,237,417]):
        y=22+42*n
        label(x,6,'Literal '+str(n+1),8.7,ink,True)
        if n<2:
            pts=[(x,y+1.68)]
            for j in range(1,24):
                z=x+j*180/23
                pts.extend([(z,pts[-1][1]),(z,y+1.68+1.68*j)])
            path(pts,teal,1.45)
            label(x+62,y+30,'23 tests',8.5,teal,True)
        path([(x,y-1.68),(x,y+1.68)],ink,2.4)
        dot(x,y+1.68,3.2,gold if n==2 else ink)
    c.save()
def lanes():
    start('lanes',144)
    label(90,130,'Simple cubic',10,ink,True)
    label(335,130,'Face-centered cubic',10,ink,True)
    path([(180,8),(180,138)],line,.6)
    path([(39,77),(141,77)],line,1.5)
    path([(90,42),(90,112)],line,1.5)
    for x,y,t,k in [(39,77,'AB',teal),(141,77,'BC',gold),(90,77,'AC',ink),(90,112,'AC',ink),(90,42,'AC',ink)]:
        dot(x,y,12,k);label(x,y-3,t,8.7,white,True)
    label(90,11,'Two passes and one return for AC',8.5,faded)
    for y,vals,txt in [(99,'AAAXBCC','Before'),(62,'AXXXBCC','During'),(25,'AAAXBCC','After')]:
        label(190,y-3,txt,8.5,faded,False,'left')
        for j,h in enumerate(vals):
            k=teal if h=='A' else ink if h=='X' else gold
            box(236+j*30,y-11,28,22,k)
            label(250+j*30,y-3,'AB' if h=='A' else 'AC' if h=='X' else 'BC',8.6,white,True)
    for j in [1,2]:
        x=250+j*30
        path([(x,86),(x,76)],ink,.9);path([(x-2,79),(x,76),(x+2,79)],ink,.9)
        path([(x,49),(x,39)],ink,.9);path([(x-2,42),(x,39),(x+2,42)],ink,.9)
    c.save()
def fold():
    start('nested',116)
    for x,diag in [(57,False),(298,True)]:
        dx=19
        def pt(a,b):return x+a*dx,42+b*14
        path([pt(a,b) for a,b in [(0,0),(-1,0)]+([] if diag else [(-1,1)])+[(0,1)]],gold,1.7)
        for v in (0,1):
            h=2*v-1
            p=[(0,v),(0,v+h),(1,v+h),(1,v),(2,v),(2,v+h),(2,v+2*h),(3,v+2*h),(3,v+h),(3,v),(4,v),(5,v),(6,v)]
            path([pt(*ab) for ab in p],ink,1.45)
            for ab in p:dot(*pt(*ab),2.3,white,ink)
        for a in (0,2,4):
            path([pt(a,0),pt(a,1)],teal,1.5,[1.5,1.7])
            for b in (0,1):dot(*pt(a,b),3.8,teal)
        label(x+40,101,'Even inner gap' if diag else 'Odd inner gap',9.5,ink,True)
    path([(229,9),(229,107)],line,.6)
    c.save()
if __name__=='__main__':
    levels();wells();delay();lanes();fold()

def switch():
    start("switch",126)
    def position(i,j):return (40+22.5*i,94-31*j)
    for i in [0,2,6,7,11,12,16,18]:
        label(position(i,0)[0],110,str(i),8.5,faded)
    label(12,110,'x',9,faded,True)
    for j,l in enumerate("abc"):label(12,position(0,j)[1]-3,l,9,ink,True)
    def trace(pts,color):
        path([position(i,j) for i,j in pts],color,2)
        for (i,j) in pts:
            dot(*position(i,j),3.6,color if i in {0,1,2,6,7,11,12,16,17,18} else white,color)
    trace([(i,0) for i in range(12)]+[(i,1) for i in range(11,6,-1)]+[(i,2) for i in range(7,19)],teal)
    trace([(i,2) for i in range(7)]+[(i,1) for i in range(6,-1,-1)],gold)
    trace([(i,1) for i in range(18,11,-1)]+[(i,0) for i in range(12,19)],gold)
    label(95,7,'Supply reversal',8.8,gold,True)
    label(240,7,'Active data path',8.8,teal,True)
    label(380,7,'Supply reversal',8.8,gold,True)
    c.save()
def sweep():
    start('sweep',146)
    for x in [158,198,238,278]:
        box(x,57,40,28,mint,teal)
    for n in range(3):
        y=92+10*n;a=103+18*n;b=373-18*n;h=15+14*n
        if n==2:h=71
        path([(8,y),(a,y),(a,h),(b,h),(b,y),(452,y)],(faded,ink,teal)[n],1.5)
    path([(8,126),(452,126)],gold,1.5)
    label(237,132,'Later pass',8.5,gold,True)
    label(238,2,'Two earlier passes',8.5,ink,True)
    label(48,70,'Approach',8.5,faded)
    label(412,70,'Approach',8.5,faded)
    c.save()
if __name__=='__main__':
    switch();sweep()

# The gate and interface diagrams are adapted from the individual proofs.
def appendix_diagrams():
    from reportlab.pdfgen.canvas import Canvas
    from reportlab.lib.colors import HexColor
    ink,teal,linegray,amber=map(HexColor,["#142F46","#006963","#A6B6BC","#AB4B17"])
    def diagram(folder):
        # Coordinate chart (x,y). The hexagon is a ball in the triangular norm.
        c = canvas.Canvas(str(folder/'gates.pdf'), pagesize=(460,139), invariant=1)
        c.setAuthor('Serafim Batzoglou')
        c.setTitle('The two gate placements in lattice coordinates')
        c.setLineJoin(1)
        c.setLineCap(1)
        def line(x,y,X,Y,colour,weight=1):
            c.setStrokeColor(colour)
            c.setLineWidth(weight)
            c.line(x,y,X,Y)
        for n,label in enumerate(('FALSE','TRUE')):
            x = 91+229*n
            g = x+34*n
            def text(x,y,t,size=9,color=ink):
                c.setFillColor(color)
                c.setFont('Helvetica-Bold',size)
                c.drawCentredString(x,y,t)
            text(x+17,124,label,10,teal)
            line(x-78,111,x+112,111,ink,1.6)
            line(x-78,27,x+112,27,linegray,1)
            line(x+34,111,x+34,103,ink,1.6)
            h = c.beginPath()
            h.moveTo(g,103)
            for a,b in [(1,1),(1,0),(0,-1),(-1,-1),(-1,0)]:
                h.lineTo(g+34*a,69+34*b)
            h.close()
            c.setStrokeColor(teal)
            c.setFillColor(HexColor('#DCF2ED'))
            c.setLineWidth(1.3)
            c.drawPath(h,fill=1,stroke=1)
            c.setFillColor(ink)
            c.circle(g,69,2.1,fill=1,stroke=0)
            text(g,77,'center',8)
            c.circle(x+34,111,2.6,fill=1,stroke=0)
            line(g-34,35,g,35,amber,2.8)
            for j,t in [(-1,'s - 1'),(0,'s'),(1,'s + 1')]:
                a = x+j*34
                line(a,24,a,30,ink,.8)
                text(a,11,t,9)
        c.showPage()
        c.save()
    intervals={
        'D':[(0,1),(3,4),(4,5),(5,6)],
        'O':[(0,4),(4,6)],
        'B':[(1,2),(2,3)],
        'C':[],
    }
    table={
        'OCO':('-0+','-0+','-0+','-0+','+0-','+0-'),
        'DBO':('-0+','0-+','0++','+0+','-0-','+0-'),
        'OBD':('-0+','-+0','--0','-0-','+0+','+0-'),
    }

    def event(role,k):
        return next(((a,b) for a,b in intervals[role] if a<=k<b),None)

    def signed(roles,k):
        L=[]
        for i,s in enumerate(table[roles][k]):
            assert (s!='0')==bool(event(roles[i],k))
            for a in {'0':[0],'+':[1,2,3],'-':[3,2,1]}[s]:
                L.append((i,a))
        assert len(L)==7
        return tuple(L)
    INK='#142C3A'
    TEAL='#AB4B17'
    COPPER='#142F46'
    BLUE='#006963'
    MUTED='#526572'
    PALE='#F0F5F6'
    def label(c,x,y,s,col=INK,size=9,font='Helvetica',align=0):
        c.setFillColor(HexColor(col))
        c.setFont(font,size)
        [c.drawCentredString,c.drawString,c.drawRightString][align](x,y,s)

    def line(c,x,y,a,b,col=INK,width=1):
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(width)
        c.line(x,y,a,b)

    def arrow(c,x,y,d,col):
        for j in [-1,1]:line(c,x,y,x-d*3,y+j*1.9,col,1.1)

    def stripe(p):
        c=Canvas(str(p),pagesize=(460,170),invariant=1)
        c.setAuthor('Serafim Batzoglou')
        c.setTitle(p.stem)
        c.setLineCap(1)
        # Plot in a sheared projection with vertical coordinate s-z.
        def pt(z,s):return 43+22*z,80+5.9*(s-z)
        def f(z):return z-2*((z+5)//6)
        def g(z):return f(z)-2-2*(z%6==0)
        def dot(z,s,h):
            x,y=pt(z,s)
            c.setStrokeColor(HexColor(INK))
            c.setFillColor(HexColor(INK if h else '#FFFFFF'))
            c.setLineWidth(.95)
            c.circle(x,y,3.25,stroke=1,fill=1)
        for z in [0,6,12,18]:
            x,_=pt(z,0)
            line(c,x,10,x,156,'#CCD8DF',.7)
            label(c,x,159,'marker '+str(z//6),MUTED,8)
        path=[(0,-2)]+[(z,f(z)+d) for z in range(1,7) for d in [0,2]]
        path+=[(z,10+g(z)+d) for z in range(6,12) for d in [-2,0]]+[(12,10+f(12)-2)]
        for a,b in zip(path,path[1:]):
            line(c,*pt(*a),*pt(*b),TEAL,2)
        for z in range(19):
            for m in (0,10):
                for s in range(g(z)+m,f(z)+m+1,2):dot(z,s,True)
                for s in [g(z)+m-2,f(z)+m+2]:
                    if 5<pt(z,s)[1]<155:dot(z,s,False)
        for z,s in [path[0],path[-1]]:
            x,y=pt(z,s)
            c.setLineWidth(1.5)
            c.setStrokeColor(HexColor(COPPER))
            c.circle(x,y,5.7,stroke=1,fill=0)
        label(c,8,131,'upper',MUTED,8,align=1)
        label(c,8,56,'lower',MUTED,8,align=1)
        x,y=pt(6,f(6)+2)
        c.setStrokeColor(HexColor(COPPER))
        c.setLineWidth(1.1)
        c.roundRect(x-5,y-5,10,21.8,4,stroke=1,fill=0)
        c.showPage()
        c.save()

    def lanes(p):
        c=Canvas(str(p),pagesize=(460,151),invariant=1)
        c.setAuthor('Serafim Batzoglou')
        c.setTitle(p.stem)
        c.setLineCap(1)
        colors=[BLUE,COPPER,TEAL]
        rows=[signed('DBO',k) for k in range(6)]
        def y(i):return 105-15*i
        for k,col in enumerate(colors):
            x=[74,212,351][k]
            line(c,x-17,141,x-3,141,col,2)
            label(c,x+3,138,['AB donor','AC center','BC neighbor'][k],col,9,'Helvetica-Bold',1)
        for j in range(7):label(c,17,y(j)-3,str(j+1),MUTED,8)
        for k in range(7):
            x=34+67*k
            line(c,x,6,x,114,'#D2DEE3',.7)
        for k,L in enumerate(rows):
            x=34+67*k
            label(c,x+33.5,119,'unit '+str(k),MUTED,8)
            for j,(r,a) in enumerate(L):
                col=colors[r]
                left=right=0
                if a:
                    start,end=event('DBO'[r],k)
                    if start==k and a!=1:left=4
                    if end==k+1 and a!=3:right=4
                line(c,x+left,y(j),x+67-right,y(j),col,1.75)
                arrow(c,x+33.5,y(j),-1 if a==2 else 1,col)
                if a==2 and left:line(c,x+4,y(j),x+4,y(L.index((r,3))),col,1.75)
                if a==2 and right:line(c,x+63,y(j),x+63,y(L.index((r,1))),col,1.75)
        c.showPage()
        c.save()
    diagram(out)
    stripe(out/'stripe.pdf')
    lanes(out/'turns.pdf')
if __name__=='__main__':appendix_diagrams()
