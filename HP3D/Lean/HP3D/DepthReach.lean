module

public import HP3D.DepthPlain

/-! Use a descending suffix of cuts and an internal block of rises. The extra H, when present, is the last post's top. Inner holes occupy the final pair. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


theorem level (x z : ℤ) {n : ℕ} {l h : ℕ → ℕ}
    (a : ∀ i < n, l i=0) (b : Traversal x z n (fun _ => 0) h) : Traversal x z n l h := by
  have u : band x z n l h = band x z n (fun _ => 0) h := by
    ext p
    simp only [band,Set.mem_ofPred_eq]
    constructor <;> rintro ⟨e,i,d,y⟩ <;> exact ⟨e,i,d,by simpa [a _ d] using y⟩
  unfold Traversal
  rw [u,sum_congr rfl (g:=fun i => h i-0)
    (fun i g => by simp [a i (mem_range.mp g)])]
  exact b

namespace Valid

variable {w : Choice} {k m : ℕ} (h : Valid w k m)
include h

theorem regular (i : ℕ) :
    (0 < i → i+1<w.n → w.high k i ≤ w.high k (i+1)+1) ∧
    (0 < i → i+2<w.n → w.high k (i+1) ≤ w.high k i) := by
  have := h.alone
  unfold Choice.high
  split_ifs <;> omega

theorem uniform (e : 0 < w.e) (i : ℕ) (a : i < w.n) : w.high k i=w.high k 0 := by
  have := h.equal e
  have := h.alone
  have := h.wide
  unfold Choice.high
  split_ifs <;> omega

theorem traverse (x z : ℤ) : Traversal x z w.n w.low (w.high k) := by
  have v (i : ℕ) (a : i<w.n) : 0 < w.high k i :=
    (Nat.zero_le _).trans_lt (h.bounds i a).2.2
  have u := h.wide
  have d := fun i => (h.regular i).1
  have g := fun i => (h.regular i).2
  by_cases e : w.e=0
  · apply level _ _ _ (plain x z u v d g)
    intro i _
    simp [Choice.low,e]
  have f := h.pair (by omega)
  have endPair (s : ℕ) (a : w.n=s+2) (b : ℤ) :
      Traversal b z 2 (fun i => w.low (s+i)) (fun i => w.high k (s+i)) := by
    apply two _ _ (h.bounds (s+0) (by omega)).2.2 (h.bounds (s+1) (by omega)).2.2 <;>
      simp [Choice.low,a] <;> omega
  by_cases t : w.n=2
  · rw [t]
    simpa only [zero_add] using endPair 0 t x
  obtain ⟨s,a⟩ := Nat.exists_eq_add_of_le u
  rw [add_comm] at a
  rw [a]
  refine Traversal.concat ?_ (endPair s a _) (by decide) ?_ ?_
  · refine level _ _ ?_ (plain x z (by omega) (fun i j => v i (by omega))
      (fun i l r => d i l (by omega)) (fun i l r => g i l (by omega)))
    intro i y
    unfold Choice.low
    split_ifs <;> omega
  · rw [h.uniform (by omega) s (by omega),h.uniform (by omega) (s-1) (by omega)]
  rw [h.uniform (by omega) s (by omega),h.uniform (by omega) (s-1) (by omega)]
  omega

end Valid

end HP3D.Profile.Runs.Depth
