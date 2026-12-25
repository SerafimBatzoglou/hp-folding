"""S106. Directly check the coupled product by drawing cuts and counting contacts."""
from collections import Counter
from itertools import product, groupby
from random import Random

from bilateral import groups,cuts
from matched_edges import bonus,label
from marked_inserts import plans,realize,SIZES

C = Counter()


def credit(x,y,n):
    X,Y = groups(x),groups(y[::-1])
    i,j = set(x),set(y)
    types = {g:label(g,i,j,1) for g in X}
    types.update({g:label(g,j,i,-1) for g in Y})
    eligible = [sum(types[g] in (3,4,6,7,8) for g in arm) for arm in (X,Y)]
    G = 0
    for seq in cuts(X,Y):
        for k,(g,t) in enumerate(seq):
            a,b = types[g],types[t]
            D = (t[0]-g[0])%n
            if D<=2*(len(g)+len(t)-2):
                C["overlaps"] += 1
                G += 2 if D==1 else 3+int(min(a,b)>=8)
            elif k:
                G += bonus(a,b)
            elif n-D>=5 and g[0]-1 in j and t[0]+1 in i:
                G += 2
    return G,*eligible


def audit(w,rate):
    h = [i for i,c in enumerate(w) if c=='H']
    n = len(w)+4+len(w)%2
    b = next((t for t,i in enumerate(h) if (i-h[t-1])%2),None)
    if b is None:
        return
    C["words"] += 1
    u = sum(i+1==j for i,j in zip(h,h[1:]))
    for p in (0,1):
        x,y = ([i for i in h if i%2==par] for par in (p,1-p))
        a,l = len(groups(x)),len(groups(y))
        E,F = [],[]
        for col,run in groupby(h[b:]+h[:b],key=lambda i:i%2):
            cnt = sum(i-1 not in h and i+1 not in h for i in run)
            if cnt:
                (E if col==p else F).append(cnt)
        Z = sum(min(i,j) for i in E for j in F)
        G,r,s = credit(x,y,n)
        need = len(x)*len(y)+2*a*l-2*u+G+2*Z-min(len(F),r)*min(len(E),s)
        total = 0
        for v,m,seq in plans(w,p):
            C["cuts"] += 1
            used = [i for left,right in seq for i in left]
            used += [j for left,right in seq for j in right][::-1]
            assert len(set(used))==len(used)
            assert sum((j-i)%n for i,j in zip(used,used[1:]+used[:1]))==n
            C["reversed"] += sum(g[0]%2!=p for g,t in seq)
            total += max(5,2*v+m%2)
            if C["cuts"]%rate==0:
                walk = realize(w,m,seq)
                assert len(w)==len(set(walk))==len(walk)
                def dist(i,j):
                    return sum(abs(a-b) for a,b in zip(walk[i],walk[j]))
                assert all(dist(i,i+1)==1 for i in range(len(w)-1))
                value = sum(dist(i,j)==1 for i in h for j in h if i+1<j)
                assert value>=v,(w,m,seq,value,v)
                C["drawings"] += 1
                C["contacts"] += value
        assert total>=need,(w,x,y,G,r,s,E,F,Z,total,need)


def main():
    for n in range(1,13):
        for t in product("HP",repeat=n):
            audit(''.join(t),1 if n<=9 else 53)
    print('small',dict(C),flush=True)
    rng = Random(106)
    for m,M in sorted(SIZES):
        for j in range(160):
            sites = [0]*(m-2)+[1]*M
            rng.shuffle(sites)
            w = 'H'
            for col in sites+[0]:
                t = rng.choice([0,0,1,1,2,3,19] if j%2 else [0,0,0,0,1])
                w += 'P'*(2*t+(len(w)-col)%2)+'H'
            audit(w,4 if j<6 else 101)
    print('all',dict(C))


if __name__=="__main__":
    main()

def integrated():
    from solve import best,score
    from matched_edges import candidate
    from inserts import candidate as base
    from marked_inserts import candidate as combined
    from unit_switch import search,realize as draw_directed

    rng = Random(1061)
    for m,M in sorted(SIZES):
        # Put all isolated majority sites in a single run. The other
        # parity supplies doubles, allowing a direct check of the interval fallback.
        w = "HP"*(m//2-1)+"H"+"PP"+"HPPP"*(M-1)+"H"+"PP"+"HP"*(m-m//2-1)+"H"
        assert (w[::2].count("H"),w[1::2].count("H"))==(m,M)
        want = (2*m+2)//3+1
        value,plan = search(w,1)
        assert score(w,draw_directed(w,plan,True))>=value>=want

        # Both ends minority, nontrivial clusters and backbone edges.
        middle = [0]*(m-2)+[1]*M
        rng.shuffle(middle)
        w = "H"
        for c in middle+[0]:
            w += "P"*(((len(w)-c)%2)+2*rng.randrange(2))+"H"
        assert w[::2].count("H")==m and w[1::2].count("H")==M
        vals = [score(w,a) for a in (base(w),combined(w),candidate(w,request=(M,want)),best(w))]
        assert vals[-1]>=want
        print("counts, target, scores",m,M,want,vals,flush=True)


if __name__=="__main__":
    integrated()
