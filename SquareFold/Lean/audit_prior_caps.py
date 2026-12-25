"""Compare S93 row incidences with direct enumeration on the original sites.

Exercise worst possible restoration for ordinary offers, even when the
drawing rules would decline one. For insertions use just the two tips.
"""
from ast import literal_eval
from subprocess import run
from audit_readings import sample
from flag_pairs import row


SOURCE = """
import SquareFold.PriorUsage
open SquareFold SquareFold.Alignment SquareFold.Units SquareHP

def word (d n : ℕ) := (List.range d).map (fun i => if n.testBit i then Letter.H else Letter.P)
def test (d n : ℕ) (even : Bool) : List ℤ :=
  let w := word d n
  let s := side w even
  let t := side w (!even)
  if e : Disjoint s t then
    if h : units t < units s then
      let restore : Prior.Gains := fun m =>
        if !m.insertion && decide (m.center-2 ∈ X (!m.centerLeft) s) then 1 else 0
      let cost := fun u => Prior.total e h u (Prior.touches restore)
      let ins := fun u => Prior.total e h u (fun m =>
        if m.insertion then Prior.touches restore m else 0)
      [Prior.countFlags e h false, Prior.countFlags e h true,
       cost true, ins true, cost false, ins false]
    else []
  else []

#eval show IO Unit from do
  for (d,n,p) in (TESTS : List (ℕ × ℕ × Bool)) do IO.println (test d n p)
"""


def expected(x, y):
    A, B = row(x, y, 1), row(x, y, -1)
    out = [sum(r[-1] for r in a) for a in (A,B)]
    edges = sum(abs(i-j)==1 for i in x for j in y)
    for priority in (0,1):
        ins, base = set(), set()
        for i, (a, b, r, f) in enumerate(A):
            for j, (c, d, s, g) in enumerate(B):
                if r == s == 0:
                    p, q = A[i-1], B[j-1]
                    if not p[2] or not q[2]:
                        continue
                    l, k = (p,c) if (p[2],priority)<(q[2],1-priority) else (q,a)
                    if l[3] and abs(l[1][-1]-k[-1])==1:
                        assert a[-1]-c[-1]==2 and len(a)==2
                        assert c[-1] not in ins
                        ins.add(c[-1])
                    continue
                left = (r,priority)<(s,1-priority)
                for v in (a if left else c):
                    for w in (d if left else b):
                        if abs(v-w)==1:
                            edge = (left,v,w)
                            assert edge not in base
                            base.add(edge)
        assert len(ins) <= len(x)-len(A) and len(base) <= 2*edges
        out.extend([len(base)+len(ins),len(ins)])
    return out


if __name__ == '__main__':
    assert __debug__
    tests = list(sample())
    collisions = 0
    for off in range(0,len(tests),160):
        group = tests[off:off+160]
        arg = ','.join(f'({d},{n},{"true" if p == 0 else "false"})'
                       for (d,n,p),_,_ in group)
        cmd = ['lake','env','lean','-DwarningAsError=true','--stdin']
        result = run(cmd, text=True, input=SOURCE.replace('TESTS','['+arg+']'),
                     capture_output=True,check=True)
        for ((d,n,p),_,y), line in zip(group,result.stdout.splitlines(),strict=True):
            x = [i for i in range(p,d,2) if n >> i & 1]
            ref = expected(x,y)
            assert literal_eval(line)==ref, (d,n,p,ref,line)
            collisions += ref[3]+ref[5]
    print(len(tests),'rows paired,',collisions,'inserted contacts charged.')
    assert collisions > 0
