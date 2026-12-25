"""S128. Trace exception replacements and all selected-word requests."""
from audit_concentration import C, check_walk
from audit_lift import audit
from concentration import CENTER_TARGETS
import swing


def example(s,single,mode,other=None):
    # The first three units of s are X,Y,X. Place a new X next
    # to the Y. After deleting this Y unit it either joins the
    # preceding X, stands alone, or joins the following X.
    sites = [0]
    removed = []
    for i in range(1,len(s)):
        if i==1:
            if mode<=0:
                sites.append(2 if mode<0 else 4)
                removed.append(sites[-1]+1)
            else:
                removed.append(3)
            if i not in (single,other):
                removed.append(removed[-1]+2)
            sites.extend(removed)
            if mode>0:
                sites.append(sites[-1]+1)
        else:
            gap = (2 if mode>0 else 3) if i==2 else (3 if s[i]!=s[i-1] else 4)
            sites.append(sites[-1]+gap)
            if s[i]=="Y" and i not in (single,other):
                sites.append(sites[-1]+2)
    word = ["P"]*(sites[-1]+1)
    for v in sites:
        word[v]="H"
    full = "".join(word)
    assert full[::2].count("H")==20 and full[1::2].count("H")==37-int(other is not None)
    for v in removed:
        word[v]="P"
    masked = "".join(word)
    assert "HH" not in masked
    return full,masked


def substitutions():
    lowest = 100
    for w in ("X"*13+"Y"*7+"XY"*5+"X"+"Y"*7,
              "X"*7+"YX"*5+"Y"+"X"*7+"Y"*13):
        assert w.count("X")==w.count("Y")==19
        for k in range(len(w)):
            s=w[k:]+w[:k]
            if not s.startswith("XYX"):
                continue
            for j,b in enumerate(s):
                if b!="Y":
                    continue
                for mode in (-1,0,1):
                    full,masked=example(s,j,mode)
                    weight,plan=swing.search(masked)
                    assert weight>=54
                    walk=swing.fold(masked,plan)
                    assert check_walk(full,walk)>=check_walk(masked,walk)>=weight//2
                    lowest=min(lowest,weight)
                    C["substitutions"]+=1
    assert C["substitutions"]==627
    print("minimum weight",lowest,dict(C),flush=True)


if __name__=="__main__":
    audit(CENTER_TARGETS,(25,73),128,tuple(CENTER_TARGETS),(76,77))
    substitutions()
