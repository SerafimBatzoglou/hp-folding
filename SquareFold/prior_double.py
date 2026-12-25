"""S93. Restore both members of a center after a double partner."""
from bilateral import groups
from flag_pairs import row
from restore_centers import split
from switch_ends import ends, fold


def alignment(A,B,shift,tie):
    """S90's pairs with extra restores and the new charge for unchanged roles."""
    a = len(A)
    rows = A,B[shift:]+B[:shift]
    sender = []
    for v,u in zip(*rows):
        i,j = v[2],u[2]
        sender.append(None if i==j==0 else tie if i==j else int(i>j))
    pairs = []
    for i,s in enumerate(sender):
        if s is None:
            continue
        v,u = rows[s],rows[1-s]
        x,y = v[i][0],u[i][1]
        near = v[i-1][3] and sender[i-1]==1-s
        prior = sender[i-1]==s and len(u[i-1][1])==2
        # No insertion can intervene here. An insertion needs a doubly plain column.
        if near or (len(y)==1 and not prior):
            x = x[-1:]
        w = 2+len(y)-int(near and len(y)==1)
        if len(x)==2:
            w += len(y) if prior else 1
        pairs.append((x,y,w) if not s else (y,x,w))
        j = (i+1)%a
        if v[i][3] and not u[j][2]:
            r,t = v[i][1][-1:],u[j][0][-1:]
            cost = 1+int(u[i][3])
            pairs.append((r,t,cost) if not s else (t,r,cost))
    return pairs


def plans(x,y,n):
    if len(groups(x))<=len(groups(y)):
        return
    A,B = row(x,y,1),row(x,y,-1)
    for shift in range(len(A)):
        for tie in (0,1):
            for part in split(alignment(A,B,shift,tie),n):
                yield ends(part,n)
