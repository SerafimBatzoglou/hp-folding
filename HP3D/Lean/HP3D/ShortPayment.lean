module

public import HP3D.ShortDirection

/-! Unconditional choice between the positive and negative short requests. The full return table through three internal runs uses just these paths and the contour. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Face
open Grid Lower FccHP

variable {p q : ℤ} {w : Gaps}

theorem fallback (d : p-1 ≤ q ∧ q ≤ p+1) (m : 1 ≤ positives w) (extra : Bool) :
    Earn w p q true extra 0 := by
  have := long_enough w
  obtain ⟨v,t,h,c⟩ := contour 0 0 p q d (Lower.span w) (by omega)
  refine ⟨v,t.mono ?_,h,c.mono (by decide),∅,Nat.zero_le _,by simp⟩
  intro u a
  simp only [roof,top,Set.mem_union,Set.mem_ofPred] at a
  simp [corridor,Allowed]
  omega

theorem through_three {k : ℕ} (h : positives w = k+1) (u : k ≤ 3)
    (a : 0 ≤ p ∧ p ≤ 2) (b : 0 ≤ q ∧ q ≤ 2) (d : p-1 ≤ q ∧ q ≤ p+1)
    (hh : Bool) (correct : hh = true ↔ Double w) :
    ∃ plus : Bool, ∀ i j : Side,
      let active := if plus then j else i
      if k = 0 ∨ active.1 = 0 then Earn w p q true false (pay k plus hh i j)
      else Earn w p q plus active.2 (pay k plus hh i j) := by
  have f := fallback (w:=w) d (by omega) false
  by_cases z : k = 0
  · exact ⟨true,fun i j => by simpa [z,pay,short] using f⟩
  obtain ⟨plus,g⟩ := direction h (by omega) a b d hh correct
  refine ⟨plus,fun i j => ?_⟩
  have small : k < 4 := by omega
  specialize g i j
  by_cases v : (if plus then j else i).1 = 0
  · simpa [z,pay,small,short,v] using f
  cases plus <;> cases hh <;> simp [Route.quote,pay,short,small,z] at g v ⊢
  all_goals simpa [v] using g

end Face

end HP3D.Profile.Runs.Returns
