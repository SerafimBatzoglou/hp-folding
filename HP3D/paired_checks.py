"""Reproduce the four supports and the uniform 139/200 comparison."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory
from charged import parameters
from fold import thin,wide
from paired import JOBS,finish,solve
from patterns import edges,crossing
from policy import ROOT
from ray_checks import ZERO,disjoint
from terrace_checks import check,local
from terraces import catalogue,matrix
from two_ends import two_ends
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')

START=((704,824),(890,990),(1029,1145),(1551,1435))
assert JOBS==(((330,-2,100,0),48),((335,0,100,50),53),
              ((337,-18,100,0),56),((352,-52,100,46),68))


def ledger(upper):
    # Recompute the per-side gains using cubic squared distances.
    cat=catalogue()
    assert len(cat)==46 and cat[0][0]==0
    bar=tuple(product(range(3),range(2),(0,)))
    assert edges(bar)+crossing(bar,bar)==22
    lines=['46']
    for m,d in cat:
        lines.append(' '.join(map(str,[3+m.bit_count(),len(d),*sorted(d)])))
    def outside(ph,m):
        out=[]
        for j in range(9):
            if m>>j&1:
                a=1+(j>=4)
                x=j if j<4 else j-4
                if ph:
                    x=2+a-x
                out.append((x-a if upper else x,1+a if upper else -a,0))
        return tuple(out)
    for ph in (0,1):
        for i,(old,_) in enumerate(cat):
            p=outside(1-ph,old)
            line=[]
            for j,(new,_) in enumerate(cat):
                q=outside(ph,new)
                b=(11+edges(q+bar)-edges(bar)+crossing(p,q)
                   +crossing(q,bar)+crossing(bar,q)-3-len(q))
                assert b==matrix(ph,upper)[j][i] and b>=0
                line.append(b)
            lines.append(' '.join(map(str,line)))
    return '\n'.join(lines)+'\n'


def supports(exe):
    labels=list(map(int,(ROOT/'paired_labels.txt').read_text().split()))
    assert len(labels)==8*1472
    tables=list(map(ledger,(0,1)))
    for i,((a,b,c,d),_) in enumerate(JOBS):
        for u in (0,1):
            t=(2*i+u)*1472
            v=labels[t:t+1472]
            assert max(v[:16])==START[i][u]
            data=f'{a} {b} {d} {START[i][u]}\n'+tables[u]+' '.join(map(str,v))
            print(a,'upper' if u else 'lower',end=' ',flush=True)
            run([exe,'paired'],input=data,check=True,text=True)


def connectors():
    # The unrepaired 25-cap can only occur with at least one positive gap.
    worst=[0]*4
    for z in (0,1):
        bar=tuple(product(range(3),range(2),(z-1,)))
        for t in range(2,26):
            for flag in range(1+(t==25)):
                word=[flag]+[0]*(t-2)
                h,s=finish(t,z,word)
                assert len(h)==t and all(p[2]>=z for p in h)
                assert h[0]==(2*z,0,z) and h[-1]==(2*z,1,z)
                check(h,s)
                if t==25 and not flag:
                    assert s==[None]*24
                else:
                    assert None not in s
                for y in (0,1):
                    dx=2*z-1
                    ray=((2*z+dx,y,z),(dx,0,0))
                    assert all(disjoint(ray,(p,ZERO)) for p in h)
                    assert all(disjoint(ray,(q,a[3])) for a in s if a for q in a[1:3])
                full={(x,y,z) for x,y,_ in bar}<=set(h)
                assert full or t<=7
                cost=16 if full else 19
                e=edges(tuple(h)+bar)-edges(bar)
                for i,((a,_,c,_),_) in enumerate(JOBS):
                    worst[i]=max(worst[i],a*t+c*(cost-e+t-1-flag))
                if t==25 and not flag:
                    assert e==(91,92)[z]
    assert worst==[3250,3375,3425,3800]
    for i,(_,loss) in enumerate(JOBS):
        assert worst[i]+sum(START[i])<=loss*100
    print('50 caps, combined interface and cap losses in hundredths',worst,flush=True)


def small():
    for h in range(2,26):
        s='H'*h
        yield max(audit(s,w) for w in (thin(s),thin(s,1),wide(s,lambda *_:'XYZ')))


def independent_slices(limit):
    # Append sizes to an already formed composition. Use no square matrices.
    def tables(link,inside):
        state=[{} for _ in range(limit+1)]
        state[0][0]=0
        for n,layer in enumerate(state):
            yield max(v+link(i,0) for i,v in layer.items())
            for j in range(1,limit-n+1):
                state[n+j][j]=inside(j)+max(v+link(i,j) for i,v in layer.items())
    def row(i,j):
        if not i*j:
            return 0
        a,b=sorted((i,j))
        return 10*a+7*(min(b,a+2)+a-2)
    f=list(tables(row,lambda n:10*(n-1)))
    def square(i):
        return 2*i-isqrt(4*i-1)-1 if i else 0
    def pair(i,j):
        return min(f[i+j],7*(square(i)+square(j))+40*min(i,j))
    for n,v in enumerate(tables(pair,lambda n:0)):
        if n:
            yield n,f[n],v,(3*v)//34


def small_subsets(table):
    # Exercise the local inequality with holes, offsets and unequal sizes.
    for i,j in product(range(64),repeat=2):
        a=[x for x in range(6) if i>>x&1]
        b=[x for x in range(6) if j>>x&1]
        weight=sum(10 if x==y else 7 for x in a for y in b if abs(x-y)<=1)
        if a and b:
            assert weight<=24*min(len(a),len(b))-7*max(0,2-abs(len(a)-len(b)))
    sites=[p for p in product(range(3),repeat=3) if sum(p)%2==0]
    assert len(sites)==14
    pairs=[(1<<i)+(1<<j) for i,p in enumerate(sites) for j,q in enumerate(sites[:i])
           if sum((a-b)**2 for a,b in zip(p,q))==2]
    for mask in range(1,1<<14):
        assert sum(mask&b==b for b in pairs)<=table[mask.bit_count()-1][3]
    print('4096 row pairs and 16383 nonempty FCC subsets',flush=True)


def continuous(h,e):
    # At the crossing z(g), each inequality is affine in g on each piece.
    # Construct the intervals on which individual lower bounds suffice.
    t=isqrt(50*h-1)+1
    c=F(9,2)+F(25,t)
    q=F(2*(6*h-e),3)
    def margins(g):
        z=max(F(0),2*q-2*g)
        target=F(139,200)*min(e-h+1+g,5*h+1-g/2-3*z/4)
        assert isinstance(target,F)
        cand=[F(8*h,3)+g-16,F(330*h-2*g,100)-48,F(337*h-18*g,100)-56]
        for (a,b,_,d),loss in [JOBS[1],JOBS[3]]:
            slope=F(d,100)
            # Balance the two lower bounds as functions of r, with l=z-r.
            terrace=(a*h+b*g)/100-loss
            sheet=F(7*h,2)+g-7-t-c*z
            r=(terrace-sheet)/(c+slope)
            cand.append(terrace-slope*r)
        return [x-target for x in cand]
    ends=sorted({F(0),F(h-1),min(max(q,F(0)),F(h-1))})
    for a,b in zip(ends,ends[1:]):
        left,right=a,b
        for x,y in zip(margins(a),margins(b)):
            if min(x,y)>=0:
                break
            if x>=0:
                left=max(left,a+(b-a)*x/(x-y))
            if y>=0:
                right=min(right,b-(b-a)*y/(y-x))
        else:
            assert left>=right,(h,a,b,left,right)


def finite(exe):
    vals=list(small())
    out=run([exe],input=' '.join(map(str,vals)),text=True,capture_output=True,check=True)
    table=[tuple(map(int,s.split())) for s in out.stdout.splitlines()]
    assert [x[0] for x in table]==list(range(1,3073))
    assert table[:100]==list(independent_slices(100))
    small_subsets(table)
    counts=list(map(int,out.stderr.split()))
    assert sum(counts)==3072*3073//2-1 and len(counts)==6
    for h,_,_,e in table[1:]:
        if h<26:
            assert 200*vals[h-2]>=139*(e-h+1)
        else:
            continuous(h,e)
    # At 3072 and above, use the large-population inequality in PAIRED.
    assert 427*3072>620000+11500*56
    print('finite pairs',sum(counts),counts,'and real intervals for 26..3072',flush=True)


def physical():
    rng=Random(130171)
    total=beads=0
    for h in (26,31,43,73,134,199,260,429,560,801):
        for motif in ([0],[1],[3],[0]*24+[1]*6+[3]*4,[1,0,2,0,0,2],None):
            gs=[motif[i%len(motif)] if motif else rng.choice([0,0,0,1,2,12,55])
                for i in range(h-1)]
            s='PPPH'+''.join('P'*m+'H' for m in gs)+'PP'
            _,g,r,_=parameters(s)
            for target,loss in JOBS:
                a,b,c,d=target
                value=audit(s,two_ends(s,target,finish))
                assert c*(value+loss)>=a*h+b*g-d*r
                total+=1
                beads+=len(s)
    print(total,'physical folds on',beads,'beads',flush=True)
    for s in ('','PPPPP','PHP','H'*25,'H'*26,'PPH'+'HPPHPHH'*15+'PP',
              'H'+('H'*24+'PH'*6+'PPPH'*4)*6):
        result=audit(s,solve(s))
        assert all(result>=audit(s,two_ends(s,target,finish)) for target,_ in JOBS
                   if s.count('H')>=26)
    print('7 complete algorithm checks',flush=True)


def main():
    local()
    connectors()
    (ROOT/'.scratch').mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT/'.scratch') as folder:
        def build(name):
            exe=Path(folder)/name
            run(['clang++','-O3','-std=c++17','-Wall','-Wextra',ROOT/(name+'.cpp'),
                 '-o',exe],check=True)
            return exe
        finite(build('paired_bound'))
        supports(build('relay_replay'))
    physical()


if __name__=='__main__':
    main()
