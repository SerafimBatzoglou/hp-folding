module

public import HP3D.CompactSavings

/-! An everywhere tight vertex potential proves a linear identity among the compact columns. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

namespace Dual.Bound

def atPoint (b : Bound) (n : ℕ) :=
  if e : n<2621 then
    let j : ArcId := ⟨n,e⟩
    decide ((read b.w b.d (dst j):ℤ) - read b.w b.d (src j) = raw j b.terms)
  else false

def tight (b : Bound) := (List.range 2621).all b.atPoint

set_option maxRecDepth 8000 in
theorem exactSum {b : Bound} (c : b.tight) {p : ArcId → ℝ} (h : Flow p) :
    amount (col p) b.terms = 0 := by
  rw [mean,← h.balance (fun u => (read b.w b.d u:ℝ))]
  apply sum_congr rfl
  intro j _
  apply congrArg (p j * ·)
  obtain ⟨n,e⟩ := j
  have q := List.all_eq_true.mp c n (List.mem_range.mpr e)
  rw [atPoint,dite_eq_left e] at q
  have s : (read b.w b.d (dst ⟨n,e⟩):ℤ) - read b.w b.d (src ⟨n,e⟩) =
      raw ⟨n,e⟩ b.terms := of_decide_eq_true q
  exact_mod_cast s.symm

end Dual.Bound

end
end HP3D.Profile.Compact
