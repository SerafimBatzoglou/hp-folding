"""Independent FCC-distance ledger, prefix proof, terminal and finite comparison."""
from collections import Counter
from functools import cache
from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory
from charged import parameters
from patterns import edges,crossing,adj
from policy import ROOT
from ray_checks import ZERO,disjoint
from reserve import (side,bridge,extras,library,matrix,reserve,JOBS,options,construct,
                     solve,end_piece,edges_at_end)
from terrace_checks import check
from walk_checks import audit
from zigzag_checks import upper

if not __debug__:
    raise RuntimeError('Use assertions')

assert JOBS==(((330,-2,0),0,(400,400)),((335,0,50),1,(400,500)),
              ((352,-52,46),3,(500,500)),((340,-12,35),None,None))
START=[(704,824),(890,990),(1551,1435),(840,1022)]
COST=[4308,4670,5707,5642]
BAR=tuple(product(range(3),range(2),(0,)))


@cache
def outside(j,p,u):
    w,h,_=library(True)[j]
    a=[]
    for x,y in h:
        b=w-1-x+y if p else x
        q=b-u*y,u+(2*u-1)*y,0
        if q not in BAR:
            a.append(q)
    return tuple(sorted(a))


def geometry():
    assert edges(BAR)==9 and crossing(BAR,BAR)==13
    lib=library(True)
    assert len(lib)==113
    stats=Counter()
    for u in (0,1):
        for j,(w,h,d) in enumerate(lib):
            assert w in (3,4) and (j>=46 or w==3) and d
            for p in (0,1):
                a=outside(j,p,u)
                assert set(a)==set(extras(j,p,u))
                assert not j or a
                assert crossing(BAR,a)<=(0 if u else 3)
                assert crossing(a,BAR)<=(4 if u else 1)
                if j<46:
                    assert crossing(a,BAR)<=(3 if u else 0)
                expected=set(a)|{(i,u,0) for i in range(3)}
                assert len(expected)==len(h)
                assert {x for x,y,_ in expected if y==u}==set(range(w))
                assert all(y>=1 if u else y<=0 for x,y,_ in expected)
                for bits in d:
                    v,r=side(j,bits,p,u)
                    assert v[0]==(p*(w-1),u,p) and v[-1]==((1-p)*(w-1),u,p)
                    assert len(v)==len(h) and set(v)=={(x,y,p) for x,y,_ in expected}
                    assert bits==sum(1<<t for t,b in enumerate(r) if b)
                    stats['ladders']+=check(v,r,u)
                    stats['rows']+=1
        for x,y,z in [(0,0,2),(2,2,1),(3,3,1),(3,2,1)]:
            a,b=(x,u,z-1),(y,u,z)
            r=bridge(a,b)
            assert adj(a,b)
            check([a,b],[r])
            t=1 if x else -1
            assert r[1:]==((x+t,u,z-1),(y+t,u,z),(t,0,0))
            stats['joins']+=1
    print(dict(stats),flush=True)


@cache
def ledger(n,u):
    lib=library(True)[:n]
    lines=[' '.join(map(str,[len(h),len(d),*sorted(d)])) for w,h,d in lib]
    total=0
    for p in (0,1):
        assert outside(0,p,u)==()
        for i,(old,_,_) in enumerate(lib):
            prev=outside(i,1-p,u)
            scores=[]
            for j,(w,h,d) in enumerate(lib):
                b=matrix(p,u,n)[j][i]
                if p and w>old:
                    assert b is None
                    scores.append(-1)
                else:
                    q=outside(j,p,u)
                    v=(11+edges(BAR+q)-9+crossing(BAR,q)+crossing(q,BAR)
                       +crossing(prev,q)-len(h))
                    assert 0<=v<=53 and v==b
                    scores.append(v)
                    total+=1
            lines.append(' '.join(map(str,scores)))
    print(n,u,total,'allowed transitions',flush=True)
    return '\n'.join(lines)+'\n'


def replay():
    paired=list(map(int,(ROOT/'paired_labels.txt').read_text().split()))
    deep=list(map(int,(ROOT/'reserve_labels.txt').read_text().split()))
    assert len(paired)==11776 and len(deep)==28928
    (ROOT/'.scratch').mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT/'.scratch') as name:
        exe=name+'/verify'
        run(['clang++','-O3','-std=c++17','-Wall','-Wextra',ROOT/'reserve_replay.cpp',
             '-o',exe],check=True)
        for job,((a,b,d),index,slack) in enumerate(JOBS):
            for u in (0,1):
                if index is None:
                    n,m,s=113,64,2000
                    v=deep[u*14464:(u+1)*14464]
                else:
                    n,m,s=46,16,slack[u]
                    k=1472*(2*index+u)
                    v=paired[k:k+1472]
                assert max(v[:m])==START[job][u]
                for p,x in product(range(2),range(16)):
                    word=int(format(x,'04b')[::-1],2)
                    test=[max(0,v[(p*n+i)*m+word]-s) for i in range(n)]
                    assert test==reserve(job,u,p,x)
                msg=f'{n} {a} {b} {d} {s}\n'+ledger(n,u)+' '.join(map(str,v))
                print(a,u,end=' ',flush=True)
                run([exe],input=msg,text=True,check=True)


@cache
def bonus(job,u,p,x,j):
    # Uniform lower bound for reserve plus the extra contacts in the join.
    q=outside(j,p,u)
    return min(y+100*crossing(outside(i,1-p,u),q)
               for i,y in enumerate(reserve(job,u,p,x%16)))


def cap_checks():
    worst=[0]*4
    stats=Counter()
    lib=library(True)
    for p in (0,1):
        below=tuple((x,y,p-1) for x,y,_ in BAR)
        for t in range(2,30):
            a,r=end_piece(t,p,-1,-1,(0,0))
            assert len(a)==t and a[0]==(2*p,0,p) and a[-1]==(2*p,1,p)
            assert all(z>=p for x,y,z in a)
            assert all(s and s[1][2]>=p and s[2][2]>=p and s[3][2]==0 for s in r)
            check(a,r)
            for u in (0,1):
                step=2*p-1
                lane=((2*p+step,u,p),(step,0,0))
                assert all(disjoint(lane,(q,ZERO)) for q in a)
                assert all(disjoint(lane,(v,s[3])) for s in r for v in s[1:3])
            full={(x,y,p) for x,y,_ in BAR}<=set(a)
            assert full or t in (2,3,4,5,7)
            e=edges(below+tuple(a))-9
            assert edges_at_end(t,p,-1,-1)==e
            stats['ordinary']+=1
            for job,((A,B,D),idx,_) in enumerate(JOBS):
                if idx is None or t<9:
                    loss=16 if full else 21 if idx is None else 19
                    worst[job]=max(worst[job],A*t+100*(loss-e+t-1))
            if t<9 or t>25:
                continue
            m=min(6,(t-1)//2)
            words=range(1<<m)
            allowed={}
            for x in words:
                allowed[x]={j for j,(_,h,d) in enumerate(lib[:46]) if len(h)<=m+1
                            and x%(1<<(len(h)-1)) in d}
                assert [(i,len(lib[i][1])) for i in sorted(allowed[x])]==options(t,x)
            avail=sorted(set.union(*allowed.values()))
            credit={}
            for i,j in product(avail,repeat=2):
                if len(lib[i][1])+len(lib[j][1])+2>t:
                    continue
                path,_=end_piece(t,p,i,j,(max(lib[i][2]),max(lib[j][2])))
                layer={(x,y,p) for x,y,_ in BAR+outside(i,p,0)+outside(j,p,1)}
                assert len(set(path))==len(path)==t
                assert set(q for q in path if q[2]==p)==layer
                assert all(z>=p for x,y,z in path)
                v=edges(below+tuple(path))-9
                assert v==edges_at_end(t,p,i,j)
                credit[i,j]=100*v
                stats['shape pairs']+=1
            for job,((A,B,D),idx,_) in enumerate(JOBS[:3]):
                for x in words:
                    # Maximize first over i, and then over j.
                    left={j:max((credit[i,j]+bonus(job,0,p,x,i) for i in allowed[x]
                                 if (i,j) in credit),default=-10**6) for j in avail}
                    for y in words:
                        b=100*e+bonus(job,0,p,x,0)+bonus(job,1,p,y,0)
                        for j in allowed[y]:
                            b=max(b,left[j]+bonus(job,1,p,y,j))
                        paid=(100-B)*(x.bit_count()+y.bit_count())
                        loss=A*t+100*(16+t-1)-b-paid
                        worst[job]=max(worst[job],loss)
                        stats['word pairs']+=1
    print(dict(stats),'maxima',worst,flush=True)
    assert [x+sum(s) for x,s in zip(worst,START)]==COST


def real_interval(h,u):
    x=isqrt(50*h-1)+1
    c=F(9,2)+F(25,x)
    rho=F(279,400)
    s=3*rho/4
    q=F(2*(6*h-u),3)

    def margins(g):
        z=max(0,2*q-2*g)
        target=rho*min(u-h+1+g,5*h+1-g/2-3*z*F(1,4))
        assert isinstance(target,F)
        sheet=F(7*h,2)+g-7-x
        lines=[F(8*h,3)+g-13]
        for ((a,b,d),_,_),loss in zip(JOBS,COST):
            L=(a*h+b*g-loss)/100
            penalty=F(d,100)
            for w in (penalty/(penalty+c),s/c):
                assert (1-w)*penalty<=c*w<=s
                lines.append((1-w)*L+w*(sheet-c*z))
        return [v-target for v in lines]

    endpoints=sorted({F(0),F(h-1),min(q,F(h-1))})
    for a,b in zip(endpoints,endpoints[1:]):
        lo,hi=a,b
        for x0,x1 in zip(margins(a),margins(b)):
            if min(x0,x1)>=0:
                break
            if x0>=0:
                lo=max(lo,a+(b-a)*x0/(x0-x1))
            if x1>=0:
                hi=min(hi,a+(b-a)*x0/(x0-x1))
        else:
            assert lo>=hi,(h,lo,hi)


def comparison(bounds):
    with TemporaryDirectory(dir=ROOT/'.scratch') as name:
        exe=name+'/bounds'
        run(['clang++','-O3','-std=c++17','-Wall','-Wextra',ROOT/'reserve_bound.cpp',
             '-o',exe],check=True)
        run([exe],input=' '.join(map(str,bounds[134:4357])),text=True,check=True)
    for h in range(134,4357):
        real_interval(h,bounds[h])
    print('4223 real gap-count intervals passed',flush=True)
    from shift import bars,start_index
    table=[]
    for h in range(134,139):
        b=audit('H'*h,bars('H'*h,start_index(12+h%12)))
        worst=min(4*max(b+g,(330*h-2*g-4308+99)//100)
                  -3*(bounds[h]-h+1+g) for g in range(h))
        table.append((b,bounds[h],worst))
    assert table==[(345,610,3),(347,615,0),(350,620,0),(354,625,3),(356,630,1)]
    print('680 three-quarter comparisons',table,flush=True)


def physical():
    rng=Random(44321)
    stats=Counter()
    for h in list(range(26,58))+[79,91,132,133,134,135,201,322,443]:
        for pattern in range(3):
            if pattern==0:
                gs=[(0,1,2,40)[h%4]]*(h-1)
            elif pattern==1:
                gs=[rng.choice([0,0,0,0,1,2,3,11]) for _ in range(h-1)]
            else:
                gs=[rng.choice([1,2,3,19]) if i%38>=24 else 0 for i in range(h-1)]
            s='P'*3+'H'+''.join('P'*i+'H' for i in gs)+'P'*5
            _,g,r,_=parameters(s)
            for job,((a,b,d),idx,_) in enumerate(JOBS):
                if idx is None and h<30:
                    continue
                record=[[],[]]
                w=construct(s,job,record)
                score=audit(s,w)
                assert 100*score>=a*h+b*g-d*r-COST[job]
                stats['walks']+=1
                stats['residues']+=len(s)
                assert len(record[0])==len(record[1])
                for u,seq in enumerate(record):
                    flags=[int(q>0) for q in (gs if u==0 else gs[::-1])]+[0]*16
                    credit=START[job][u]
                    t=old=0
                    for z,j in enumerate(seq):
                        n=113 if idx is None else 46
                        k=len(library(True)[j][1])
                        f=sum(flags[t:t+k])
                        c=sum(flags[i]>flags[i+1] for i in range(t,t+k))
                        credit+=100*matrix(z%2,u,n)[j][old]-a*k+(100-b)*f+d*c
                        t+=k
                        x=sum(flags[t+i]<<i for i in range(4))
                        assert credit>=reserve(job,u,1-z%2,x)[j]
                        old=j
                        stats['stops']+=1
    print('physical',dict(stats),flush=True)
    for s in ('','PP','HH','PHHPHPH','H'*26,'PP'+'HPHPPHHH'*29+'P','H'*135):
        h,g,r,_=parameters(s)
        value=audit(s,solve(s))
        if h>=30:
            assert all(100*value>=a*h+b*g-d*r-K
                       for ((a,b,d),_,_),K in zip(JOBS,COST))
    print('seven complete algorithm calls',flush=True)


if __name__=='__main__':
    geometry()
    replay()
    cap_checks()
    comparison(upper())
    physical()
