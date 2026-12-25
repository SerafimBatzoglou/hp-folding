"""S85 six-state certificate. Check each entry against the physical move generator."""
from hook_pairs import unit_options

# Mask relative to X, number of pending Y's, surplus in whole contacts.
states = [
    [(3,0,0)],
    [(2,0,0),(3,1,-1),(4,0,0)],
    [(2,1,0),(3,1,-1)],
    [(1,0,1)],
    [(1,1,0)],
    [(0,1,0),(3,1,-1)]
]
cases = [(d,e,k) for d,e in ((4,2),(4,4),(1,3),(3,3)) for k in (1,2)]
target = ["ACABDEAA","ABABAFAB","ABABAFAB","AAAADDAA","ACAFAAAA","ACAFAFAB"]


def successors(row,d,e,k):
    for f,p,v in row:
        a = d+2*p if d%2 else d
        gaps = ([2] if p and not d%2 else [])+[e]+[2]*(k-1)
        for rest in range(k):
            g = gaps[:len(gaps)-rest]
            for i in range(1,len(g)+1):
                for h,kind,t in unit_options(f,a,sum(g[:i]),sum(g[i:])):
                    yield h,rest,v+t-k


def main():
    count = 0
    for st,line in zip(states,target,strict=True):
        assert any(v>=0 for _,_,v in st)
        for letter,args in zip(line,cases,strict=True):
            out = list(successors(st,*args))
            for f,p,v in states[ord(letter)-65]:
                assert any(r==p and w>=v and (h==f or h<4 and h|f==h)
                           for h,r,w in out),(st,args,out)
                count += 1
    print("6 states, 48 transitions,",count,"output promises")


if __name__=="__main__":
    main()
