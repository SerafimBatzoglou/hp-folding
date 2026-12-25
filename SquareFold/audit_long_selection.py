"""Independent subset recursion and actual folds for the S78 selection test."""

from collections import Counter
from itertools import product
from math import isqrt
from random import Random

from chain import plan
from check_joined import recount
from long_changes import estimate, select, sufficient
from reflected_sites import sufficient as earlier
from sparse import realize


def measure(sites):
    if not sites:
        return 0
    y = sum(v%2 for v in sites)
    change = [(i-j)%2 for i,j in zip(sites,sites[1:]+sites[:1])]
    z = sum(b*change[k-1] for k,b in enumerate(change))
    return 2*sum(change)+2*min(y,len(sites)-y)-z


def brute(word,c):
    def best(i,pos):
        if i>=len(word):
            c["subsets"] += 1
            return measure(pos)
        skip = best(i+1,pos)
        if word[i]=="P":
            return skip
        return max(skip,best(i+2,pos+[i]))
    return best(0,[])


def check(word,c,small):
    v,h = select(word)
    assert all(word[i]=="H" for i in h)
    assert all(j-i>=2 for i,j in zip(h,h[1:]))
    assert v==measure(h)
    if small:
        assert v==brute(word,c)
    yes,sites = sufficient(word)
    assert sites==h
    m = min(word[p::2].count("H") for p in (0,1))
    a = 7*(v-6)+2*m
    assert yes==(not m or (a>0 and a*a>480*m*m))
    c["words"] += 1
    if not yes or not m:
        return
    target = (6*m+13)//8
    if m>=17:
        assert estimate(h)>2*len(h)*(target-1)
    c["passes"] += 1
    if small:
        return
    c["HH"] += "HH" in word
    c["new HH over S76"] += "HH" in word and not earlier(word)[0]
    value,pairs,moves = plan(word,extended=True)
    walk = realize(len(word),pairs,moves)
    assert len(recount(word,walk))>=value>=target
    c["drawn"] += 1


def rounding(c):
    # Check (5) outside the older test using integer comparisons only.
    for n in range(17,401):
        cutoff = isqrt(480*n*n)
        previous = isqrt(88*n*n)
        for m in range(1,n+1):
            # Smallest r with potential success (ignoring singleton penalty).
            start = max(1,1+(cutoff-2*n-7*(2*m-6))//28)
            for r in range(start,m+1):
                if 3*(2*r+m-3)+5*n>previous:
                    break
                for z in range(max(0,2*r-m),2*r+1):
                    if 7*(4*r+2*m-z-6)+2*n<=cutoff:
                        break
                    twice_p = (7 if 3*r<=m else 6)*r*r-10*r*z+4*z*z
                    assert 4*m*(m+2*r-3)+twice_p > 2*m*(3*n+2)
                    c["high density" if 3*r>m else "low density"] += 1


def main():
    c = Counter()
    rounding(c)
    for n in range(13):
        for letters in product("HP",repeat=n):
            check("".join(letters),c,True)
    print(c,flush=True)
    rng = Random(78083)
    for _ in range(180):
        word = "H"
        for j in range(rng.randrange(9,25)):
            word += "PPH"+"PH"*rng.randrange(2,6)
        i = rng.randrange(1,len(word)-2)
        word = word[:i]+"H"+word[i+1:]
        check(word,c,False)
    for _ in range(180):
        p = rng.uniform(.15,.88)
        word = "".join("H" if rng.random()<p else "P" for i in range(rng.randrange(40,130)))
        check(word,c,False)
    print(c)


if __name__=="__main__":
    main()
