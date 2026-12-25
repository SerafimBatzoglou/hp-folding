"""S121. Independent whole-cluster grammar and physical-arm induction."""
from collections import defaultdict
from replay_cluster_pairs import advance, stronger
from replay_dense_partners import partners


def steps(left):
    if left:
        yield 2,0
    else:
        yield 4,0
        yield 4,1


def transitions(key,node):
    # Choose the opening center on the forward arm. Guess the complete
    # X cluster at its first site. A turn can abandon the unused suffix.
    for change in ((True,False) if key else (True,)):
        if change:
            arm,x,y = (not key[0] if key else True),0,(0,())
        else:
            arm,x,y = key
        first = 5 if change and key and key[2]=="C" else 3
        light = y in ("B","C")
        for d,u in steps(x):
            a = (first if change else d,)
            for e,v in partners((0,(2,)) if light else y,"A"):
                for r,z in partners(v,"A"):
                    b = (3 if change else e,r)
                    yield (arm,u,z),advance(node,*((a,b) if arm else (b,a)),4)
            if light or y==(0,()):
                b = (3 if change else 4,2)
                yield (arm,u,"B"),advance(node,*((a,b) if arm else (b,a)),3)
                for t,w in steps(u):
                    c = a+(t,)
                    yield (arm,w,"C"),advance(node,*((c,b) if arm else (b,c)),6)


def main():
    live = defaultdict(list)
    todo = [(None,None)]
    tested = 0
    for key,row in todo:
        if row is not None and row not in live[key]:
            continue
        for k,new in transitions(key,row):
            tested += 1
            if any(stronger(new,r) for r in live[k]):
                continue
            live[k] = [r for r in live[k] if not stronger(r,new)]
            live[k].append(new)
            todo.append((k,new))
    cert = [(None,None)]+[(key,r) for key,rows in live.items() for r in rows]
    edges = 0
    for key,row in cert:
        for k,new in transitions(key,row):
            assert any(stronger(new,r) for r in live[k])
            edges += 1
    print(len(cert),"states including root",edges,"rechecked edges",tested,"search edges")


if __name__=="__main__":
    main()
