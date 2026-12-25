"""Emit the paths and exceptional layouts for individual leaf checks."""
from pathlib import Path
from data import make, start, assemble

def entries(lines):
    where = {}
    for i,line in enumerate(Path("../mobile.txt").read_text().splitlines()):
        w=line.split()[0]
        where[w]=1 | i<<2
        where[w[::-1]]=3 | i<<2
    for line in lines:
        w,orient,*xs=line.split()
        if orient=="C":
            yield where[w]
            continue
        assert len(xs)==len(w)<64 and orient in ("R","F")
        yield (orient=="R")<<1 | len(w)<<2 | sum(int(v)<<(8+18*i) for i,v in enumerate(xs))

N=41754
BATCHES=32
def chunk(i,rows):
    a=N*i//BATCHES
    b=N*(i+1)//BATCHES
    base="Trace" if i<2 else "Cases"+str(i-2)
    data=list(entries(rows[a:b]))
    assert len(data)==b-a
    with open("Ratio/Cases"+str(i)+".lean","w") as f:
        start(f,base)
        make(f,"Trace.check","leaf"+str(i),data,None,48)
        print("end Ratio.Pack",file=f)

def generate():
    rows=Path("../.scratch/cases.txt").read_text().splitlines()
    assert len(rows)==N
    for i in range(BATCHES):
        chunk(i,rows)
    with open("Ratio/Individuals.lean","w") as f:
        start(f,"Cases30\npublic import Ratio.Cases31")
        assemble(f,"leaf","Trace.check",BATCHES,N)
        print("""
def individual (i : ℕ) := Trace.direct (leafData i)

theorem case_plan (i : ℕ) (hi : i < 41754) : ShortPlan (individual i) :=
  Trace.verified (leafData_ok i hi)

end Ratio.Pack""",file=f)

if __name__=="__main__":
    generate()
