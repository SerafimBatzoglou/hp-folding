"""S129. Check every two-singleton substitution and representative solver walks."""
from itertools import combinations
from audit_center_circles import example
from audit_concentration import check_walk, C
from audit_lift import audit
from concentration import SLACK_TARGETS
import swing


def substitutions():
    lowest = 100
    for w in ("X"*13+"Y"*7+"XY"*5+"X"+"Y"*7,
              "X"*7+"YX"*5+"Y"+"X"*7+"Y"*13):
        for k in range(len(w)):
            s = w[k:]+w[:k]
            if not s.startswith("XYX"):
                continue
            for i,j in combinations((r for r,x in enumerate(s) if x=="Y"),2):
                for mode in (-1,0,1):
                    full,masked = example(s,i,mode,j)
                    weight,plan = swing.search(masked)
                    assert weight>=52
                    walk = swing.fold(masked,plan)
                    assert check_walk(full,walk)>=check_walk(masked,walk)>=weight//2
                    lowest = min(lowest,weight)
                    C["replacements"] += 1
            print("minimum weight",lowest,dict(C),flush=True)
    assert C["replacements"]==5643


if __name__=="__main__":
    audit(SLACK_TARGETS,(12,35),129,tuple(SLACK_TARGETS),(73,74,75))
    substitutions()
