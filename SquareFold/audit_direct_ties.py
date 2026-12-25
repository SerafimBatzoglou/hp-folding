"""Explain the two detailed-profile totals by isolating the optional orientation at c=64."""
from functools import cache
from subprocess import check_output

from check_retain_counts import tables
from check_slots import check


def read(program,key):
    data=" ".join(map(str,key))+"\n"
    n,*flat=map(int,check_output([".scratch/"+program],input=data,text=True).split())
    assert n>0 and flat and len(flat)%4==0
    return n,sorted(zip(*[iter(flat)]*4))


def frontier(rows):
    return sorted(row for row in rows if not any(
        g<=row[0] and v>=row[1] and i>=row[2] and j>=row[3]
        and (g,v,i,j)!=row for g,v,i,j in rows))


def verify():
    cases={200*(w-1)//69+1 for w in range(22,312)}|{62,68}
    counts={}

    @cache
    def lookup(q,x,k,y):
        # Isolate only the additional X=32, Y=31 orientation when a=b.
        # Other inventories have already been checked by both programs.
        if k+2*y!=31 or 32-x!=k+y:
            return []
        key=q,x,k,y
        # With L=31 and a>=b, no other request can use this key.
        assert [c for c in sorted(cases) if 31 in ((c-1)//2,c//2)
                and c-1-31-x>=k+y]==[64]
        num,unit=read("lift_units",key)
        count,edge=read("lift_edges",key)
        assert count==num
        assert frontier([(g,q-miss,i,j) for g,miss,i,j in edge])==unit
        counts[key]=num
        return unit

    check(targets={64:23},lookup=lookup,coarse=tables(42),retighten=True,direct=True)
    print("additional tie keys and profiles",len(counts),sum(counts.values()))
    assert 11632+len(counts)==11660
    assert 214356967790+sum(counts.values())==214367988811


if __name__=="__main__":
    verify()
