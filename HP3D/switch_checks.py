"""Full geometry and prefix verification for SWITCH.md."""
from collections import Counter
from fractions import Fraction as F
from io import StringIO
from itertools import combinations
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from charged import parameters
from fold import gap
from patterns import adj
from policy import ROOT
from ray_checks import ZERO,check_ladder,disjoint
from relay import row,library,plan,relay,values
from relay_checks import geometry
from switches import menu,shapes,switches,choose,switched,solve
from terrace_checks import check
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')


def witness(j,bits,long,stats):
    width,h,_=shapes()[j]
    local=choose(j,bits,long or 0)
    for p in (0,1):
        path,lanes=row(j,local,p,0,True)
        assert len(path)==len(h)==len(lanes)+1
        assert path[0]==(p*(width-1),0,0)
        assert path[-1]==((1-p)*(width-1),0,0)
        assert set(path)=={(width-1-x+a if p else x,-a,0) for x,a in h}
        assert bits==sum(1<<t for t,q in enumerate(lanes) if q)
        if long is None:
            stats['ordinary ladders']+=check(path,lanes,0)
            stats['ordinary']+=1
            continue
        stats['typed']+=1
        items=[(q,ZERO) for q in path]
        for i,(a,b,t) in enumerate(zip(path,path[1:],lanes)):
            if not (bits>>i&1):
                assert adj(a,b)
            elif long>>i&1:
                rays=check_ladder(a,b,{m:gap(m,*t) for m in range(2,6)})
                assert all(q[2]==v[2]==0 and q[1]<0 and v[1]<=0 for q,v in rays)
                items.extend(rays)
                stats['typed ladders']+=1
                if all(not(adj(q,a) and adj(q,b)) for q,_ in rays):
                    stats['no common entrance']+=1
            else:
                q,=gap(1,*t)
                assert adj(a,q) and adj(q,b) and q[2]==0 and q[1]<0
                items.append((q,ZERO))
                stats['singletons']+=1
        assert all(disjoint(a,b) for a,b in combinations(items,2))


def table():
    f=StringIO()
    geometry(f,deep=True,with_prices=False)
    lines=f.getvalue().splitlines()
    assert int(lines[0])==len(shapes())==113 and len(lines)==340
    stats=Counter()
    words=[]
    for j,(w,h,d) in enumerate(shapes()):
        width,shape,old=library(True)[j]
        assert (w,h)==(width,shape) and old.keys()<=d.keys()
        for x in d.keys()-old.keys():
            witness(j,x,None,stats)
        extra=switches().get(j,set())
        assert d.keys().isdisjoint(extra)
        for x in extra:
            assert 0<x<1<<(len(h)-1)
            stats['switch words']+=1
            ones=[i for i in range(len(h)-1) if x>>i&1]
            for variant in range(1<<len(ones)):
                long=sum(1<<i for u,i in enumerate(ones) if variant>>u&1)
                witness(j,x,long,stats)
        words.append(d.keys()|extra)
        lines[j+1]=' '.join(map(str,[len(h),len(words[j]),*sorted(words[j])]))
    for word in range(8192):
        expected=[(j,len(h)) for j,(_,h,_) in enumerate(shapes())
                  if word&((1<<(len(h)-1))-1) in words[j]]
        assert menu(word)==expected
    assert (stats['switch words'],stats['typed'],stats['ordinary'])==(644,23376,15560)
    assert sum(map(len,words))==14545
    print(dict(stats),'8192 menus',flush=True)
    return '\n'.join(lines)+'\n'


def forward(gs):
    # Advance the front one row at a time using the declared words directly.
    h=len(gs)+1
    tab=[{} for _ in range(h+12)]
    tab[0][0,0]=0
    for s,entry in enumerate(tab):
        for j,(_,shape,d) in enumerate(shapes()):
            k=len(shape)
            if s+k>=len(tab):
                continue
            x=sum(1<<t for t,g in enumerate(gs[s:s+k-1]) if g)
            if x not in d and x not in switches().get(j,()):
                continue
            out=tab[s+k]
            for (p,i),v in entry.items():
                b=values(p%2,True)[j][i]
                key=(p+1)%4,j
                if b is not None:
                    out[key]=max(out.get(key,-1),v+b)
    return max(3*v-8*d for d,entry in enumerate(tab[h:])
               for (p,i),v in entry.items() if p==2)


def physical():
    rng=Random(225312)
    count=Counter()
    for h in (141,179,281,420):
        for m,motif in enumerate(([0]*24+[2]*14,[0]*18+[1]*2+[0]+[1]*11,
                                  [0]*14+[1,2,1,2,2,5],[0,3,1,0,0,1],
                                  [0]*9+[2,3,0,0,0,1,1,3,2],None)):
            gs=[motif[i%len(motif)] if motif else rng.choice([0,0,0,1,2,17])
                for i in range(h-1)]
            s='P'*m+'H'+''.join('P'*q+'H' for q in gs)+'P'*(8-m)
            _,g,r,l=parameters(s)
            v=audit(s,switched(s))
            old=audit(s,relay(s,True))
            schedule=plan(gs,True,menu=menu)
            prev=raw=size=0
            for i,(j,x) in enumerate(schedule):
                assert x==sum(1<<t for t,q in enumerate(gs[size:size+len(shapes()[j][1])-1]) if q)
                raw+=values(i%2,True)[j][prev]
                size+=len(shapes()[j][1])
                prev=j
                if x in switches().get(j,()) and i not in (len(schedule)//2-1,len(schedule)//2):
                    count['physical switch rows']+=1
            d=size-h
            assert 0<=d<=11 and len(schedule)%4==2 and v>=raw+g-160-11*d
            assert 200*(3*raw-8*d)>=3*(726*h-309*g-122*r)-9702
            assert 200*v>=726*h-109*g-122*r-200*268
            if h==141:
                assert 3*raw-8*d==forward(gs)
                count['forward']+=1
            count['strict gains']+=int(v>old)
            count['largest gain']=max(count['largest gain'],v-old)
            count['walks']+=2
            count['beads']+=2*len(s)
            if h==141 and m in (0,5):
                assert audit(s,solve(s))>=v
                count['portfolio']+=1
    for s in ('','P'*14,'HPHHHPPH','H'*140):
        audit(s,solve(s))
        count['portfolio']+=1
    print(dict(count),flush=True)
    assert count['strict gains'] and count['physical switch rows']


def verify(ledger):
    labels=(ROOT/'switch_labels.txt').read_text()
    v=list(map(int,labels.split()))
    assert (len(v),min(v),max(v),max(v[:16]))==(3616,438,3232,3094)
    (ROOT/'.scratch').mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT/'.scratch') as d:
        exe=Path(d)/'replay'
        run(['clang++','-std=c++17','-Wall','-Wextra','-O3',
             ROOT/'bulk_replay.cpp','-o',exe],check=True)
        # Negative control. Leave only the bare row eligible on all-zero blocks.
        corrupted=ledger.splitlines()
        for j in range(2,114):
            corrupted[j]=corrupted[j].split()[0]+' 1 1'
        bad=run([exe,'switch'],input='\n'.join(corrupted)+'\n'+labels,
                text=True,capture_output=True)
        assert bad.returncode==1 and bad.stderr.strip()=='uncovered continuation'
        print('corrupted catalogue rejected',flush=True)
        result=run([exe,'switch'],input=ledger+labels,text=True,
                   capture_output=True,check=True)
        print(result.stdout,end='',flush=True)
        loss,counts=result.stdout.splitlines()
        assert counts=='3616 roots 468216296 nodes 234109956 leaves 123 consumed'
        return int(loss.split()[0])


def compare(loss):
    assert loss==9702 and F(loss,600)+160+(11-F(8,3))*11<=268
    rho=F(20978,29017)
    def blend(a,b,c):
        return (76500*F(a)+10489*F(b)+62*F(c))/87051
    assert blend(1,1,1)==1
    assert blend(F(726,200),F(7,2),F(17,4))==5*rho
    assert blend(F(109,200),-1,F(17,4))==rho/2
    assert blend(F(122,200),0,F(1,4))<=3*rho/4
    assert blend(0,F(9,2),0)==3*rho/4
    print('exact comparison',rho,flush=True)


if __name__=='__main__':
    compare(verify(table()))
    physical()
