"""Independent check of the restricted S93 restoration rule.

Compare the exact Lean offers with direct rank comparisons on the
archived rows. Also test the local physical conditions on every adjacent
pair, across the seam as well as inside. This supplies no proof inputs.
"""
from ast import literal_eval
from subprocess import run
from audit_readings import sample
from flag_pairs import row
from prior_double import alignment


SOURCE = """
import SquareFold.PriorGains
open SquareFold SquareFold.Alignment SquareFold.Units SquareHP

def word (d n : ℕ) := (List.range d).map (fun i => if n.testBit i then Letter.H else Letter.P)
def fields (g : Prior.Gains) (m : Offer) : List ℤ :=
  [if m.centerLeft then 1 else 0, m.center, m.tip, if m.singleton then 1 else 2,
   if m.insertion then 1 else 0, m.charge, g m]

def check (d n : ℕ) (even : Bool) : List (List (List ℤ)) :=
  let w := word d n
  let s := side w even
  let t := side w (!even)
  if e : Disjoint s t then
    if h : units t < units s then
      let g := Prior.rule e h
      (List.range (units s)).flatMap fun k =>
        [true,false].map fun u => (Prior.plan e h u k).map (fields g)
    else []
  else []

#eval show IO Unit from do
  for (d,n,p) in (TESTS : List (ℕ × ℕ × Bool)) do IO.println (check d n p)
"""


def fixtures():
    yield from sample()
    # Long blocks of double centers followed by a mix of partner sizes.
    for m in range(3, 12):
        for k in (0,1,2):
            x = list(range(0,4*m,2))
            y = [4*m+4*i+1+2*j for i in range(m-1) for j in range(1 if i%3==k else 2)]
            yield (max(y)+1,sum(1<<j for j in x+y),0),x,y


def expected(A,B,shift,priority):
    rows = A,B[shift:]+B[:shift]
    out = []
    for i, (v,w) in enumerate(zip(*rows)):
        s = priority if v[2]==w[2] else int(v[2]>w[2])
        if v[2]==w[2]==0:
            l,r = rows[0][i-1][2],rows[1][i-1][2]
            s = priority if l==r else int(l>r)
        V,U = rows[s],rows[1-s]
        X,_,r,_ = V[i]
        _,Y,t,_ = U[i]
        p,q = V[i-1], U[i-1]
        if r==t==0:
            if p[3] and q[2]:
                out.append([s, (2*s-1)*U[i][0][-1], (1-2*s)*p[1][-1],
                            1,1,1+int(q[3]),0])
            continue
        near = p[3] and (p[2]>t-1 or p[2]==t-1 and priority!=s)
        g = 0
        if len(X)==2 and not p[3]:
            if r<=1:
                g = int(len(Y)==2)
            elif len(U[i][0])==2:
                g = int(len(Y)==2)+int(len(q[1])==2)
        out.append([1-s,(1-2*s)*X[-1],(2*s-1)*Y[-1],len(Y),0,
                    2+len(Y)-int(near and len(Y)==1),g])
    return out


def physical(L,x,y,n):
    if not L:
        return
    def heads(a):
        left,c,t,size,*_ = a
        p = (c,t-2*(size-1))
        return p if left else p[::-1]
    for j in range(2):
        assert sum(heads(L[i-1])[j]>=heads(a)[j] for i,a in enumerate(L))==1
    for i,a in enumerate(L):
        left,c,t,size,ins,price,g = a
        sign = 2*left-1
        assert sign*c in x and -sign*t in y and -sign*(t-2*(size-1)) in y
        assert 0<=g<=size and price<=size+2
        assert not g or (not ins and sign*(c-2) in x)
        if len(L)==1:
            continue
        prev = L[i-1]
        same = left==prev[0]
        step = [(b-a)%n for a,b in zip(heads(prev),heads(L[i]))]
        width = 2*(prev[3]-1)
        d = step[1-left] - (0 if same else width)
        e = step[left] - (width if same else 0)
        if same:
            assert d%2==e%2==0 and d>=4 and e>=6-2*size
        else:
            assert d%2==e%2==1 and d>=1 and e>=3
            assert size==2 or price <= (2 if d==1 else 1 if e==3 else 3)
        if g:
            assert d>=3
            assert (size==2 and g==1) or (same and prev[3]==2)


if __name__ == '__main__':
    assert __debug__
    tests = list(fixtures())
    shifts = offers = restored = doubles = singles = reduced = 0
    for off in range(0,len(tests),160):
        batch = tests[off:off+160]
        arg = ','.join(f'({d},{n},{"true" if p == 0 else "false"})'
                       for (d,n,p),_,_ in batch)
        cmd = ['lake','env','lean','-DwarningAsError=true','--stdin']
        result = run(cmd, text=True, input=SOURCE.replace('TESTS','['+arg+']'),
                     capture_output=True,check=True)
        for ((d,n,p),_,y),line in zip(batch,result.stdout.splitlines(),strict=True):
            x = [i for i in range(p,d,2) if n >> i & 1]
            A,B = row(x,y,1),row(x,y,-1)
            data = literal_eval(line)
            assert len(data)==2*len(A)
            for z,L in enumerate(data):
                k,u = divmod(z,2)
                ref = expected(A,B,k,u)
                assert L==ref,(d,n,p,k,u,L,ref)
                physical(L,x,y,d+4+d%2)
                full = sum(a[2] for a in alignment(A,B,k,u))
                got = sum(a[5]+a[6] for a in L)
                assert got<=full
                reduced += got<full
                shifts += 1
                offers += len(L)
                restored += sum(a[6]>0 for a in L)
                doubles += sum(a[6]==2 for a in L)
                singles += sum(a[6]>0 and a[3]==1 for a in L)
    print(len(tests),'row pairs,',shifts,'shifts,',offers,'offers,',restored,
          'restores,',doubles,'two-unit gains,',singles,'restores against a singleton,',
          reduced,'shifts below full S93.')
    assert min(singles,doubles,reduced)>0
