module
public import TriAPX.FillInsert

/-! Transfer a site from the slit-to-exit reading to its absolute
backbone time, subtracting only the start of the swept path. -/
@[expose] public section
namespace TriAPX
namespace Pocket.Insert
variable {P : Pocket} (I : P.Insert)

theorem mirrorSite {s : ℤ} {z : Site} (m : I.path.Shows s z) :
    I.reading.Shows (P.path.len+1+(I.path.len-s)) z := by
  have := P.path.nonneg
  obtain ⟨l,r,p⟩ := m
  refine ⟨by omega,?_,?_⟩
  · change _ ≤ I.path.len+1+P.path.len
    omega
  rw [I.read _ (by omega)]
  change I.path.atTime (I.path.len-(I.path.len-s)) = z
  rwa [sub_sub_cancel]

end Pocket.Insert

namespace Patch.Single
variable (A : Single) (a : Assignment A.v)

theorem sweptRead {s : ℤ} {z : Site} (m : (A.insertPath a).Shows s z) :
    (A.sweptPath a).Shows
      ((A.rail.J.T.offset : ℤ)+A.rail.J.data.s-s-A.sweepStart) (z+A.P.midpoint) := by
  have q : (A.pocketInsert a).path.Shows s (z+A.P.midpoint) :=
    ⟨m.1,m.2.1,congrArg (· + A.P.midpoint) m.2.2⟩
  have u : (A.pocketInsert a).path.len = (A.rail.J.data.s : ℤ) := A.insertSize a
  have p := (A.pocketInsert a).mirrorSite q
  rw [u] at p
  rw [A.sweepOffset,show A.sweepStart+A.P.pocket.path.len+1+(A.rail.J.data.s : ℤ)-
      s-A.sweepStart = A.P.pocket.path.len+1+((A.rail.J.data.s : ℤ)-s) by ring]
  exact p

end Patch.Single
end TriAPX
