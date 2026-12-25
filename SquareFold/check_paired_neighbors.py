"""S123. Independent finite check by shortest paths on the five gap types."""
from collections import deque

# Letters are the sets of sides that advance by two. A parity change is None.
alphabet = (None,)+tuple(frozenset(i for i in range(2) if mask>>i&1)
                       for mask in range(4))
clear = alphabet[-1]


def next_states(state):
    # before = None also works as a sentinel. No conflict across a change.
    rays,before,now,parity,first,last = state
    for after in alphabet:
        if rays==clear:
            if now is None:
                gain,free = 3,frozenset()
            else:
                gain = 2
                if now==clear:
                    # If only one side will advance by two, keep the other clear.
                    free = clear-after if after and len(after)==1 else frozenset({1})
                else:
                    free = now
        else:
            gain = 1
            free = rays|now if now else clear
        event = (before is not None and now is not None and len(before|now)==1)
        # A long-long center on one arm faces a short advance on the other.
        f = 1-parity if event and first is None else first
        l = 0 if event else (None if last is None else 1-last)
        dest = free,now,after,1-parity,f,l
        yield dest,2*gain-3+event


def check():
    root = [(clear,None,a,0,None,None) for a in alphabet]
    dist = dict.fromkeys(root,0)
    queue = deque(root)
    while queue:
        node = queue.popleft()
        for nxt,weight in next_states(node):
            cost = dist[node]+weight
            assert cost>=0
            if cost<dist.get(nxt,10**9):
                dist[nxt] = cost
                queue.append(nxt)
    # Recheck the potential, including all initial states and all outgoing edges.
    assert all(dist[t]==0 for t in root)
    edges = tight = 0
    for t,cost in dist.items():
        for v,w in next_states(t):
            edges += 1
            assert 0<=dist[v]<=cost+w
        if cost==0 and t[-2] is not None:
            assert t[-2:]==(0,1)
            tight += 1
    print(len(dist),"states",edges,"edges",tight,"tight states with conflicts")


if __name__=="__main__":
    check()
