"""Independent physical, cylinder, geometric upper and ratio checks for ZIGZAG."""
from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from charged import parameters
from offsets import station_edges
from paired_checks import independent_slices
from patterns import fcc
from policy import ROOT
from walk_checks import DELTAS,audit
from zigzag import W,SIZE,T,point,tables,credits,zigzag,solve

if not __debug__:
    raise RuntimeError('Use assertions')


def cylinder():
    assert (W,SIZE,T)==(20,400,800)
    assert set(point(i) for i in range(T))==set(product(range(20),range(20),range(2)))
    index={fcc(point(i)):i for i in range(-T,2*T)}
    assert len(index)==3*T
    degree,forward,cut,pairs=tables()
    assert set(pairs)=={1,2,4,6,8,10,12}
    direct=[0]*T
    for i in range(T):
        x,y,z=fcc(point(i))
        near=[index.get((x+a,y+b,z+c)) for a,b,c in DELTAS]
        steps=[v-i for v in near if v is not None]
        assert 1 in steps and -1 in steps
        assert degree[i]==len(steps) and forward[i]==sum(d>0 for d in steps)
        for d in pairs:
            assert pairs[d][i]==int(d in steps)
        for step in steps:
            for k in range(1,step+1):
                direct[(i+k)%T]+=1
    assert direct==cut
    assert (sum(degree),sum(forward),sum(cut))==(9124,4562,958346)
    assert [sum(pairs[d]) for d in sorted(pairs)]==[800,742,20,20,18,20,18]
    print('800 starts, 4562 forward edges, 958346 cut incidences',flush=True)


def upper():
    (ROOT/'.scratch').mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT/'.scratch') as name:
        def build(src):
            exe=Path(name)/src
            run(['clang++','-O3','-Wall','-Wextra','-std=c++17',ROOT/(src+'.cpp'),
                 '-o',exe],check=True)
            return exe
        data=run([build('zigzag_bound')],capture_output=True,text=True,check=True).stdout
        run([build('zigzag_defect')],input=data,text=True,check=True)
    tab=[tuple(map(int,x.split())) for x in data.splitlines()]
    assert len(tab)==10999 and tab[:100]==list(independent_slices(100))
    assert all(n==j and e==3*w//34 and 0<=e<=6*n for j,(n,f,w,e) in enumerate(tab,1))
    return [0]+[e for n,f,w,e in tab]


def sheet_edges(n):
    # Directly count full planes, their interfaces, then the last prefix.
    result=0
    for w in range(2,101):
        q,t=divmod(n,2*w)
        if not q:
            continue
        v=q*(4*w-3)+(q-1)*(5*w-2)
        if t>=2:
            u=t//2
            v+=(4*u-3)+(5*u-2)
        v+=t%2
        assert v==station_edges(n,w)
        result=max(result,v)
    return result


def finite(U):
    J=[sheet_edges(n) for n in range(11014)]
    totals=Counter()
    worst=None
    for h in range(134,11000):
        for d in range(h//800+1):
            x=h//100-7*d
            base=4*J[h+d]-36*d+1
            G=h+3*U[h]-base
            for l in range(d,x+1):
                B=76*h-4*base-9*l
                if G<=0 or B<=0:
                    totals['sheet']+=1
                    continue
                # At the worst vertex multiply the g,r coordinates by 198.
                g=min(198*G,9*B)
                r=min(g,(198*B-22*g)//9)
                assert 22*g+9*r<=198*B and r>=0
                rhs=2624*g+672*r
                # Check also via three nonnegative linear combinations
                # of the constraints, independent of the vertex calculation.
                assert rhs==min(3296*198*G,2624*9*B,
                                2624*198*G+672*22*(B-22*G))
                margin=198*(762*h-3020*x-576*l-958146)-rhs
                assert margin>=0,(h,d,l,x,G,B)
                entry=(margin,h,d,l,x)
                worst=entry if worst is None else min(entry,worst)
                totals['zigzag']+=1
    print('finite',dict(totals),'minimum scaled slack and h,d,l,x',worst,flush=True)
    assert 2624*9>672*22 and 576*22<2624*9
    assert 5248*18<11*3020*7
    h=11000
    b=1+isqrt((50*801*h-1)//800)
    assert 800*b*b>=50*801*h
    assert 11*(762*h-3020*(h//100)-958146)>5248*(h+31+4*b)
    print('large-size check, square root ceiling',b,flush=True)


def counts(core):
    h,g,r,l=parameters(core)
    x=core.count('P')-g
    P={i for i,s in enumerate(core) if s=='P'}
    def links(d):
        return sum(i+d in P for i in P)
    assert links(1)==x
    assert links(2)==x-l+g-r
    for k in range(2,7):
        assert links(2*k)>=g-k*r-(k-1)*l
    return 3762*h-2924*g-3020*x-1122*r-1026*l-957546


def physical():
    count=0
    for n in range(10):
        for gaps in product((0,1,2),repeat=n):
            core='H'+''.join('P'*a+'H' for a in gaps)
            counts(core)
            count+=1
    rng=Random(229)
    cases=['H', 'HPHHPPPHPHPHH', 'H'+'PH'*37]
    for s in cases:
        for t,b in enumerate(credits(s)):
            actual=audit(s,[point(t+j) for j in range(len(s))])
            assert actual>=b-s.count('H')+1+s.count('HP')
    for n in (137,785,801,900,2702,8323,8715,11000,18037):
        gaps=[rng.choice([0]*9+[1,1,1,2,3,16]) for _ in range(n-1)]
        cases.extend(['H'+''.join('P'*a+'H' for a in gaps),
                      'H'+('PH'*(n//4))+'H'*(n-1-n//4)])
    for core in cases:
        s='PP'+core+'PPPP'
        value=audit(s,zigzag(s))
        h,g,r,l=parameters(s)
        C=credits(core)
        assert value>=max(C)-h+1+g
        assert sum(C)-800*(h-1-g)>=counts(core)
    for word in ('','PP','H','HPH','PPH'+'HHPHPHPP'*37+'PP','H'*134):
        audit(word,solve(word))
    print(count,'gap lists, 2400 direct offsets,',len(cases),'zigzags, 6 combined walks',
          flush=True)


if __name__=='__main__':
    cylinder()
    finite(upper())
    physical()
