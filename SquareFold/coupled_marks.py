"""S88. Credit an extra contact for two incoming HH marks in symmetric cuts."""
from bilateral import cuts, draw, groups, price
from hook_pairs import options
from ledger import mark, transitions
from strip import score
from swing import schedule
from unit_switch import costs, lists


def incoming(pair, X, Y):
    a,b = pair
    return len(a)==1 and a[0]-1 in Y and any(z+1 in X for z in b)


def plans(x,y,n):
    X,Y = set(x),set(y)
    for pairs in cuts(groups(x),groups(y[::-1])):
        a,b = pairs[-1]
        if (b[0]-a[0])%n < 1+2*(len(a)+len(b)-2):
            pairs.pop()
        if pairs:
            bonus = sum(incoming(pair,X,Y) for pair in pairs[1:])
            w = sum(price(*pair) for pair in pairs) + 2*bonus
            yield w//2-costs(pairs,n),w,pairs


def fold(word,w,pairs,*,joined=False):
    ring = word if joined else word+'P'*(4+len(word)%2)
    n = len(ring)

    def choices(f,d,e,r,s,i,j):
        if r or f==4:
            yield from options(f,d,e,r)
        else:
            a,b = mark(ring,i,i+s*d,s),mark(ring,j,j-s*e,-s)
            for out,bonus,code in transitions(a,b,f):
                yield out,"ledger/"+str(code),1+bonus

    value,steps = schedule(pairs,n,positioned=choices,required=w-1)
    walk = draw(word,steps,joined=joined)
    assert score(word,walk)>=value-costs(pairs,n)+int(joined and word[0]==word[-1]=="H")
    return walk


def candidate(word):
    n = len(word)+4+len(word)%2
    x,y = sorted(lists(word),key=lambda h:(-len(groups(h)),len(h)))
    top = 0
    walk = [(i,0) for i in range(len(word))]
    for reverse in (False,True):
        if reverse:
            x,y = ([len(word)-1-i for i in reversed(arm)] for arm in (x,y))
        val,w,plan = max(plans(x,y,n),key=lambda row:row[0],default=(0,0,[]))
        if val>top:
            drawn = fold(word[::-1] if reverse else word,w,plan)
            walk = drawn[::-1] if reverse else drawn
            top = val
    return walk
