module

public import SquareHP.PackingTest

/-! Running the sweep always leaves a packing, even when no loss
    bound is available. The loss analysis compares against any valid
    exceptional set, without computing that set. -/
@[expose] public section
namespace SquareHP.Strip
open Sweep
variable (b : ℕ) (n : ℕ → ℕ) (r : ℕ → ℕ → ℤ) (p : ℕ → ℕ → Site)
  (v : ℕ → Site) (Q Z e : ℤ)

def repair := scan (test n r p v Q Z e) (pairs b)

variable {b n r p v Q Z e} {I D : Finset ℕ} (index : ∀ i, i ∈ I ↔ i < b)
include index

theorem repaired : Packing I (repair b n r p v Q Z e) n r p v Q Z e := by
  apply Packing.of_test
  · apply Sweep.subset
    intro t h
    obtain ⟨x,y⟩ := mem_pairs.mp h
    exact ⟨(index _).mpr x,(index _).mpr y⟩
  intro i m u k h w
  have z := mem_pairs.mpr (And.intro ((index _).mp m) ((index _).mp h))
  exact ((covers (test n r p v Q Z e) _ _ z).resolve_left u).resolve_left w

theorem repair_bound (G : Packing I D n r p v Q Z e) :
    (repair b n r p v Q Z e).card ≤ 2*D.card := by
  apply Sweep.cost
  intro t h
  obtain ⟨x,y⟩ := mem_pairs.mp h
  apply or_iff_not_imp_left.mpr
  intro i
  apply or_iff_not_imp_left.mpr
  intro j
  exact G.test_ok _ ((index _).mpr x) i _ ((index _).mpr y) j

end SquareHP.Strip
namespace SquareHP.Rails.Instance
variable (A : Instance) (f : Fold A.word)

def removed := Strip.repair (2*A.s.m+2*A.s.q) A.stock.len A.stock.rad (A.centers f)
  (A.axes f) A.stock.Q A.s.unitZ A.error

theorem repaired : A.Packed f (A.removed f) := Strip.repaired (fun _ => A.index_iff)

theorem removed_count (low : 672*(A.s.ceiling-f.score) < A.s.mobile) :
    (A.removed f).card*3 ≤ 800*(A.s.ceiling-f.score)+6*66690 := by
  obtain ⟨D,G,h⟩ := A.packed f low
  have u : (A.removed f).card ≤ 2*D.card := Strip.repair_bound (fun _ => A.index_iff) G
  omega

end SquareHP.Rails.Instance
