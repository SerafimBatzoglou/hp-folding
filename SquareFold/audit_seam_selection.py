"""Exercise each boundary case in the one-omission proof, including X at two."""

from collections import Counter

from check_joined import recount
from check_selection import ok
from hook_pairs import fold
from selection import guaranteed


def main():
    c = Counter()
    def inspect(n,h):
        if not ok(h,0,n+4):
            return
        if 0 in h and n-1 in h:
            # The one original omission might be anywhere in the interior.
            # The validity of the seam depends only on the selected sites.
            mode, t = "both endpoints", h[1:]
        elif 0 in h:
            mode, t = "last omitted", h[1:]
        elif n-1 not in h:
            return
        elif 1 in h:
            mode, t = "first omitted with HH", h[1:]
        elif h[:2]==[2,4]:
            mode, t = "first omitted with short X pair", h[1:]
        else:
            mode, t = "first omitted, no change", h
        x = sum(i%2==0 for i in t)
        y = len(t)-x
        if min(x,y)<2:
            return
        assert ok(t,0,n),(n,h,t)
        if c[mode]<180:
            w = "".join("H" if i in h or i in (0,n-1) else "P" for i in range(n))
            contacts = recount(w,fold(w,t,0,True))
            assert (0,n-1) in contacts and len(contacts)>=guaranteed(x,y)+1
            c["walks"] += 1
        c[mode] += 1

    def visit(n,h):
        if h and (h[0]==0 or h[-1]==n-1):
            inspect(n,h)
        for j in range(h[-1]+2 if h else 0,n):
            visit(n,h+[j])

    for n in range(10,27,2):
        visit(n,[])
    print(c)


if __name__=="__main__":
    main()
