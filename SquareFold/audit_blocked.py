"""S130. Literal walks with blocked X centers, plus each solver request."""
from itertools import combinations
from random import Random
from audit_concentration import check_walk,C
from audit_lift import audit
from concentration import BLOCKED_TARGETS
import swing


def matches(s,h):
    # Scalar circular interval recurrence.
    n=len(s)
    last=before=[0]*n
    for k in range(2,n+1):
        new=[max(last[i],last[(i+1)%n],
                 before[(i+1)%n]+(s[i]!=s[(i+k-1)%n])) for i in range(n)]
        before,last=last,new
    return max(last)>=h


def layout(s,rng,trial,h,single_count,centers):
    locations=[i for i,b in enumerate(s) if b=="Y"]
    assert (len(locations)==2*h-9 or (h,len(locations)) in ((11,14),(12,16)) or
            h==16 and 19<=len(locations)<=21) and s[0]=="X"
    singles=rng.sample(locations,single_count)
    # In even trials bias towards centers that cannot help individually.
    allowed=[i for i in locations
             if trial%2 or not matches(s[:i]+"X"+s[i+1:],h)]
    rng.shuffle(allowed)
    used={}
    left=centers-s.count("X")
    for i in allowed+[j for j in locations if j not in allowed]:
        if not left:
            break
        if i in used:
            continue
        options=["before","after"]
        if i not in singles:
            options+=["inside"]
            if left>=2:
                options+=["both"]
            if (i+1 in locations and i+1 not in singles and
                i+1 not in used and trial%2 and
                (h==13 or len(locations)-len(used)>left)):
                options+=["across"]*5
        used[i]=rng.choice(options)
        if used[i]=="across":
            used[i+1]="skip"
        left-=1+(used[i]=="both")
    assert left==0
    X=[]
    Y={i:[] for i in locations}
    site=-4
    for i,c in enumerate(s):
        if c=="X":
            parts=[(0,-1)]
        else:
            style=used.get(i,"none")
            if style=="skip":
                continue
            C[style]+=1
            parts=[(0,i)] if i in singles else [(0,i),(2,i)]
            if style in ("before","both"):
                parts.insert(0,(-1,-1))
            if style in ("after","both"):
                parts.append((parts[-1][0]+1,-1))
            if style=="inside":
                parts.insert(1,(1,-1))
            if style=="across":
                parts.extend([(3,-1),(4,i+1),(6,i+1)])
        anchor=site+3-parts[0][0]
        anchor+=(anchor+int(c=="Y"))%2
        for d,j in parts:
            site=anchor+d
            if j<0:
                X.append(site)
            else:
                Y[j].append(site)
    assert len(X)==centers and all(v%2==0 for v in X)
    assert all(b-a>=4 for a,b in zip(X,X[1:]))
    assert all(v%2==1 for group in Y.values() for v in group)
    assert sorted(map(len,Y.values()))==[1]*single_count+[2]*(len(locations)-single_count)
    return X,Y


def exercise(s,rng,trial,h=13,single_count=2,centers=27):
    X,Y=layout(s,rng,trial,h,single_count,centers)
    hits={v:{i for i,group in Y.items() if any(abs(v-w)==1 for w in group)} for v in X}
    free=[v for v in X if not hits[v]]
    others=[v for v in X if hits[v]]
    def actual(use):
        deleted=set().union(*(hits[v] for v in use))
        groups=[g for i,g in Y.items() if i not in deleted]
        sites=sorted([(v,"X") for v in free+list(use)]+[(g[0],"Y") for g in groups])
        return "".join(c for _,c in sites),set(free+list(use)).union(*groups)
    seq,_=actual([])
    assert seq==s and not matches(s,h)
    whole=set(X).union(*Y.values())
    def word(sites):
        return "".join("H" if v in sites else "P" for v in range(max(whole)+1))
    for k in (1,2):
        for use in combinations(others,k):
            t,sites=actual(use)
            if not matches(t,h):
                continue
            selected=word(sites)
            assert "HH" not in selected
            value,plan=swing.search(selected)
            assert value>=4*h-single_count
            walk=swing.fold(selected,plan)
            assert check_walk(word(whole),walk)>=check_walk(selected,walk)>=value//2
            C[f"need {k}"]+=1
            return
    raise AssertionError((s,X,Y))


def examples():
    rng=Random(130)
    for s in ("XXXXXYYYYYYYYYYYYXXXXXYXYXYXYXXY",
              "XXXXXXYXYXYXYXYXXXXXYYYYYYYYYYYY",
              "XXXXXXXXXXXXYYYYYXYXYXYXYXYYYYYYY".translate(str.maketrans("XY","YX")),
              "XXXXXXXXXXXXYYYYYYXYXYXYXYXYYYYYYY",
              "XXXXXXXXXXXXYYYYYYXYXYXYXYXYXYYYYYY",
              "XXXXXXXYXYXYXYXYXXXXXXXYYYYYYYYYYYY"):
        while s[0]!="X":
            s=s[1:]+s[0]
        for j in range(24):
            exercise(s,rng,j)
    assert C["need 2"] and C["need 1"] and C["across"] and C["both"] and C["inside"]
    print("blocked examples",dict(C),flush=True)


if __name__=="__main__":
    examples()
    audit(BLOCKED_TARGETS,(23,67),130,tuple(BLOCKED_TARGETS),(70,71,72,102,103))
