"""S118. Propagate necessary conditions for a miss through all HH deletions."""
from functools import cache


@cache
def matches(r,a,b):
    a,b = max(a,b),min(a,b)
    if r==4:
        return min((5*a+9*b+19)//20,(49*b+59)//60)
    return min((3*a+6*b+12)//13,(21*b+25)//26)


def bound(r,N,L,a,b):
    f = matches(r,a,b)
    dx,dy = max(0,f+N-2*a),max(0,f+L-2*b)
    basic = 3*f + dx + dy + max(0,dx+dy-f)
    copies = matches(r,N+2*a,L+2*b)
    return max(basic,copies)


def possible(r,m,e,u):
    # At step i mark the first i HH edges at X and the others at Y.
    # Retain N=m-i and L=m+e-u+i sites, filling deletions to these budgets.
    prior = None
    for i in range(u+1):
        N,L = m-i,m+e-u+i
        if prior is None:
            choices = ((a,b) for a in range((N+1)//2,N+1)
                       for b in range((L+1)//2,L+1))
        else:
            choices = {(a-x,b+y) for a,b in prior for x in (0,1) for y in (0,1)
                       if 2*(a-x)>=N and b+y<=L}
        prior = {(a,b) for a,b in choices
                 if 8*(bound(r,N,L,a,b)//2)<3*(2*m+1+e)}
        if not prior:
            return False
    return True


def proof():
    for r in (4,5):
        last = {4:84,5:150}[r]
        for u in range(2*r+1):
            maxima = []
            for e in (0,1):
                misses = [m for m in range(26,last+1) if possible(r,m,e,u)]
                maxima.append(max(misses,default=25))
            print(r,u,*maxima)
        # Beyond the loop, clear the endpoint margin by the balanced selection.
        P,Q = (8,5) if r==4 else (36,23)
        assert 2*P>3*Q and 2*P*(last+1-r)>Q*(3*(last+1)+4)


if __name__=="__main__":
    proof()
