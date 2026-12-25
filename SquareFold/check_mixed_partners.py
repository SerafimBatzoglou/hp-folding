"""S121. X-relative half-contact induction for blocks of heavy and light partners."""
from check_cluster_pairs import step, add
from check_dense_partners import close_y, next_y


def letters(key):
    short,prev = key
    # An ordinary continuation after light starts a fresh cluster. Use
    # debt two, so four intervening sites are needed before a heavy two.
    for d in ((2,4) if prev else ())+((5 if prev=="C" else 3),):
        if short and d==2:
            continue
        fresh = d%2 or prev in ("B","C")
        starts = ([(3,(1,0))] if d%2 else [(4,(1,2))] if fresh
                  else next_y(prev,"A"))
        for e,s in starts:
            if e!=2 and (fresh or close_y(prev,"A")==0):
                yield (d,),(e,2),3,(d==2,"B")
                for t in ((4,) if d==2 else (2,4)):
                    yield (d,t),(e,2),6,(t==2,"C")
            for r,y in next_y(s,"A"):
                yield (d,),(e,r),4,(d==2,y)


def main():
    states = [((False,None),None)]
    seen = {}
    edges = 0
    for key,row in states:
        for a,b,w,k in letters(key):
            nxt = step(row,a,b,w)
            edges += 1
            assert max(nxt.values())>=0
            old = seen.setdefault(k,[])
            cover = dict(nxt)
            for (f,x,y),v in nxt.items():
                if f<4:
                    for j in range(f):
                        if j|f==f:
                            add(cover,(j,x,y),v)
            if any(all(cover.get(q,-99)>=v for q,v in rec.items()) for rec in old):
                continue
            old.append(nxt)
            states.append((k,nxt))
    print(len(states),"states including root",edges,"edges")


if __name__=="__main__":
    main()
