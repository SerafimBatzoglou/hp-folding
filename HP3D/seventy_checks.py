"""Audit the two-ended switches, support certificates and uniform comparison."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from charged import parameters
from policy import ROOT
from reserve import JOBS,edges_at_end,mask,matrix,reserve
from reserve_checks import ledger,bonus
from seventy import SUPPORTS,rows,candidate,solve
from switches import shapes,switches
from switch_checks import table
from walk_checks import audit
from zigzag_checks import upper

if not __debug__:
    raise RuntimeError('Use assertions')

assert SUPPORTS==((1,(336,0,52)),(2,(353,-52,50)),(3,(342,-12,34)))
START=((890,990),(1551,1435),(984,1188))
COST=(4695,6911,6006)


def build(folder,name):
    exe=Path(folder)/name
    run(['clang++','-O3','-std=c++17','-Wall','-Wextra',
         ROOT/(name+'.cpp'),'-o',exe],check=True)
    return exe


def replay(folder,audited):
    exe=build(folder,'reserve_replay')
    paired=list(map(int,(ROOT/'paired_labels.txt').read_text().split()))
    large=list(map(int,(ROOT/'seventy_labels.txt').read_text().split()))
    assert len(paired)==11776 and len(large)==28928
    for idx,(job,(a,b,d)) in enumerate(SUPPORTS):
        _,pair,slack=JOBS[job]
        n,look=(113,6) if pair is None else (46,4)
        first=audited.splitlines()[1:n+1]
        for x in range(1<<(13 if n==113 else 11)):
            assert rows(x,n)==[(j,len(h)) for j,(_,h,t) in enumerate(shapes()[:n])
                               if x%(1<<(len(h)-1)) in t.keys()|switches().get(j,set())]
        for u in (0,1):
            if n==113:
                v=large[u*14464:(u+1)*14464]
                s=2000
            else:
                k=1472*(2*pair+u)
                v=paired[k:k+1472]
                s=slack[u]
                if idx==0:
                    for i,delta in ([(1136,12),(1152,24),(1216,12),(1328,24)] if u==0
                                    else [(148,12)]):
                        v[i]+=delta
            assert max(v[:1<<look])==START[idx][u]
            for p,x in product(range(2),range(1<<look)):
                flags=int(format(x,'0%db'%look)[::-1],2)
                test=[max(0,v[((p*n+i)<<look)+x]-s) for i in range(n)]
                actual=reserve(job,u,p,flags%16)
                assert all(r>=t for r,t in zip(test,actual)) and len(actual)==n
            data=first+ledger(n,u).splitlines()[n:]
            assert len(data)==3*n
            msg=f'{n} {a} {b} {d} {s}\n'+'\n'.join(data)+'\n'+' '.join(map(str,v))
            print('target',a,'face',u,end=' ',flush=True)
            run([exe],input=msg,text=True,check=True)


def turns():
    # Stage 31 audits these identical cap geometries. Redo the minimax with
    # the new slopes and the actual reserves used by the folding program.
    worst=[0]*3
    tests=0
    for p,t in product(range(2),range(2,30)):
        plain=edges_at_end(t,p,-1,-1)
        for a,j in [(353,1),(342,2),(336,0)]:
            if j!=2 and t>25:
                continue
            if j==0 and t>=9:
                continue
            interface=(21 if j==2 else 19) if t in (2,3,4,5,7) else 16
            worst[j]=max(worst[j],a*t+100*(interface+t-1-plain))
        if t<9 or t>25:
            continue
        m=min(6,(t-1)//2)
        from reserve import options
        allowed=[options(t,x) for x in range(1<<m)]
        for x,lst in enumerate(allowed):
            for y,rst in enumerate(allowed):
                v=100*plain+bonus(1,0,p,x,0)+bonus(1,1,p,y,0)
                for i,k in lst:
                    for j,l in rst:
                        if k+l+2<=t:
                            v=max(v,100*edges_at_end(t,p,i,j)
                                  +bonus(1,0,p,x,i)+bonus(1,1,p,y,j))
                loss=336*t+100*(15+t-x.bit_count()-y.bit_count())-v
                worst[0]=max(worst[0],loss)
                tests+=1
    print(tests,'word pairs, turn losses',worst,flush=True)
    assert all(v+sum(s)<=k for v,s,k in zip(worst,START,COST))


def residual(h,u):
    # Integer points in the intersection of the nine strict negative
    # half-lines, computed separately on each side of the breakpoint.
    x=isqrt(50*h-1)+1
    c=F(9,2)+F(25,x)
    s=F(21,40)
    q=F(2*(6*h-u),3)
    def margins(g):
        z=max(0,2*(q-g))
        target=F(7,10)*min(u-h+1+g,5*h+1-g/2-F(3,4)*z)
        sheet=F(7*h,2)+g-7-x-c*z
        lines=[F(8*h,3)+g-13]
        for (a,b,d),loss in zip([(330,-2,0)]+[a for j,a in SUPPORTS],(4308,)+COST):
            L=(a*h+b*g-loss)/100
            penalty=F(d,100)
            for w in (penalty/(penalty+c),s/c):
                assert (1-w)*penalty<=c*w<=s
                lines.append((1-w)*L+w*sheet)
        assert all(isinstance(y,F) for y in lines)
        return [v-target for v in lines]
    cuts=sorted({F(0),F(h-1),min(q,F(h-1))})
    for a,b in zip(cuts,cuts[1:]):
        low=-(-a//1)
        high=b//1
        for l,r in zip(margins(a),margins(b)):
            if min(l,r)>=0:
                break
            if max(l,r)<0:
                continue
            root=a+(b-a)*l/(l-r)
            if l>=0:
                low=max(low,root//1+1)
            else:
                high=min(high,-(-root//1)-1)
        else:
            yield from range(low,high+1)


def comparison(folder):
    data=[]
    for name in ('stagger','stagger_forward'):
        data.append(run([build(folder,name)],capture_output=True,text=True,check=True).stdout)
    assert data[0]==data[1]
    tab=[tuple(map(int,x.split())) for x in data[0].splitlines()]
    assert len(tab)==800 and all(n==i and u==3*w//16 for i,(n,f,w,u) in enumerate(tab,1))
    bounds=[0]+[u for n,f,w,u in tab]+upper()[801:]
    print('800 geometric comparisons',flush=True)
    from shift import bars,start_index
    short=[]
    for h in range(139,154):
        b=audit('H'*h,bars('H'*h,start_index(12+h%12)))
        short.append(min(4*max(b+g,(330*h-2*g-4308+99)//100)
                         -3*(bounds[h]-h+1+g) for g in range(h)))
    print('2190 short comparisons',short,flush=True)
    assert min(short)>=0
    run([build(folder,'seventy_bound')],input=' '.join(map(str,bounds[154:6000])),
        text=True,check=True)
    left={(h,g,bounds[h]) for h in range(154,6000) for g in residual(h,bounds[h])}
    assert left=={(430,237,2151),(432,238,2162)}
    for h,g,u in left:
        x=isqrt(50*h-1)+1
        for r in range(g+1):
            for l in range(g+1):
                score=max((330*h-2*g-4308+99)//100,(336*h-52*r-4695+99)//100,
                          ((7*h+2*g-14-2*x)*x-(9*x+50)*l+2*x-1)//(2*x))
                opt=min(u-h+1+g,(20*h+4-2*g-3*(l+r))//4)
                assert 10*score>=7*opt
    print('rational intervals and',sum((g+1)**2 for h,g,u in left),'integer checks',flush=True)
    w=F(23,200)
    assert (1-w)*353/100+w*F(7,2)==F(352655,100000)
    assert (1-w)*52/100-w<=F(7,20)
    assert max((1-w)/2,w*F(9,2))<=F(21,40)
    assert (1-w)*F(COST[1],100)+7*w+F(7,10)<63
    assert F(2655,100000)*6000>=63+10*w*78 and 78**2>6000


def physical():
    rng=Random(250305)
    stats=Counter()
    for h in (26,27,29,30,31,47,68,92,139,153,154,297,430,432):
        for m in range(4):
            motif=([0],[0]*24+[1,2]*7,[0]*13+[1,2,2,1,4,2],None)[m]
            gs=[motif[i%len(motif)] if motif else rng.choice([0,0,0,1,2,19])
                for i in range(h-1)]
            s='PPH'+''.join('P'*q+'H' for q in gs)+'PPP'
            _,g,r,_=parameters(s)
            scores=[]
            for idx,(job,(a,b,d)) in enumerate(SUPPORTS):
                if h<30 and idx==2:
                    continue
                record=[[],[]]
                v=audit(s,candidate(s,idx,record))
                scores.append(v)
                assert 100*v>=a*h+b*g-d*r-COST[idx]
                stats['walks']+=1
                stats['residues']+=len(s)
                assert len(record[0])==len(record[1])
                for u,seq in enumerate(record):
                    flags=[int(q>0) for q in (gs if u==0 else gs[::-1])]+[0]*16
                    credit=START[idx][u]
                    t=old=0
                    for z,j in enumerate(seq):
                        n=113 if idx==2 else 46
                        k=len(shapes()[j][1])
                        if mask(flags[t:],k-1) in switches().get(j,()):
                            stats['switch rows']+=1
                        f=sum(flags[t:t+k])
                        c=sum(flags[i]>flags[i+1] for i in range(t,t+k))
                        credit+=100*matrix(z%2,u,n)[j][old]-a*k+(100-b)*f+d*c
                        t+=k
                        assert credit>=reserve(job,u,1-z%2,mask(flags[t:],4))[j]
                        old=j
                        stats['stops']+=1
            if h in (26,30,153,432) and m==3:
                assert audit(s,solve(s))>=max(scores)
                stats['portfolio']+=1
    assert stats['switch rows']>0
    print('physical',dict(stats),flush=True)


if __name__=='__main__':
    (ROOT/'.scratch').mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT/'.scratch') as folder:
        replay(folder,table())
        turns()
        comparison(folder)
        physical()
