"""Export an explicit Lean replay of the first 128 postorder BURST records."""

import subprocess
import sys

from pathlib import Path

def num(i):
    return 'leaf'+str(-1-i) if i<0 else 'fork'+str(i)

def bit(x):
    return 'true' if x else 'false'

def run(path, folder, count):
    edges = []
    with (folder / "proof").open() as f:
        for _ in range(count):
            x,a,b,*_ = map(int,next(f).split())
            edges.append((a,b))
    used=set(range(count))|{i for t in edges for i in t}
    data={}
    with (folder / "tags").open() as f:
        for line in f:
            i,x,k,m,h,*w=map(int,line.split())
            if i not in used:continue
            flags=','.join(bit(h>>j&1) for j in reversed(range(m)))
            tickets=','.join(f'⟨{a},{bit(j//175)},{j%175},{r}⟩' for a,j,r in zip(*[iter(w)]*3,strict=True))
            args=','.join(bit(x>>j&1) for j in reversed(range(4)))
            data[i]=f'def {num(i)} : Record := ⟨{args},[{flags}],{k if i>=0 else 0},[{tickets}]⟩'
    header="""module

public import HP3D.StripBurstBook
public import HP3D.StripBurstRecord

/-! A prefix of the ordinary-row BURST proof in postorder. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Burst.Sample

set_option maxRecDepth 32000
set_option maxHeartbeats 6500000

"""
    rows='\n'.join(data[i] for i in sorted(used))
    triples=',\n  '.join(f'({num(i)},{num(a)},{num(b)})' for i,(a,b) in enumerate(edges))
    body=header+rows+'\n\n'+f"""def items : List (Record × Record × Record) := [
  {triples}]

theorem checked : items.all (fun e => Record.check Data.side e.1 e.2.1 e.2.2) = true := by
  decide +kernel

theorem verified (r s u : Record) (a : (r,s,u) ∈ items) :
    Record.Leads Data.side r false s ∧ Record.Leads Data.side r true u :=
  Record.both Data.book (List.all_eq_true.mp checked _ a)

end HP3D.Profile.Runs.Strip.Detour.Library.Burst.Sample
"""
    Path(path).write_text(body)


if __name__ == "__main__":
    folder = Path(sys.argv[1]).resolve()
    count = 128
    subprocess.run(
        [folder / "check_strip_burst", folder / "geometry", folder / "proof",
         str(count), folder / "tags"], check=True,
    )
    run(Path(__file__).resolve().parents[1]/"HP3D/StripBurstSample.lean", folder, count)
