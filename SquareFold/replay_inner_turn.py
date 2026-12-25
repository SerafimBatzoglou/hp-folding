"""S94. Independent signed-gap closure, followed by all sixteen terminal tests."""
from itertools import product
from replay_matched_edges import covers, successors, advance


def check():
    pending,required = [None],[]
    for node in pending:
        if node is not None and node not in required:
            continue
        for t in successors(node):
            if any(covers(t,r) for r in required):
                continue
            required = [r for r in required if not covers(r,t)]
            pending.append(t)
            required.append(t)
    n = 0
    for node in [None]+required:
        for t in successors(node):
            assert any(covers(t,r) for r in required)
            n += 1
    for node in required:
        for x,y in product([2,-2,4,-4],repeat=2):
            fourth = x==-4 or y==-4 or x==y==-2
            advance(node,(x,),(y,),int(fourth))
    return len(required)+1,n,len(required)*16


if __name__=="__main__":
    print("states, ordinary and final checks",check())
