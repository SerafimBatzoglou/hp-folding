module

public import HP3D.DepthReach

/-! Exact counts for the different types of vacancies and high sites and the number of H residues in a traversal. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Choice

def shortened (w : Choice) (i : ℕ) := if w.n ≤ i+w.q then 1 else 0
def raised (w : Choice) (i : ℕ) :=
  (if 0 < i ∧ i ≤ w.a then 1 else 0) + (if i=w.n-1 then w.c else 0)

end Choice

namespace Valid

variable {w : Choice} {k m : ℕ} (h : Valid w k m)
include h

theorem count_cut : ∑ i ∈ range w.n, w.shortened i = w.q := by
  have := h.cut
  unfold Choice.shortened
  rw [sum_boole,show {i ∈ range w.n | w.n ≤ i+w.q}=Ico (w.n-w.q) w.n by
    ext i; simp; omega,Nat.card_Ico,Nat.cast_id]
  omega

theorem count_high : ∑ i ∈ range w.n, w.raised i = w.a+w.c := by
  have := h.rise
  unfold Choice.raised
  rw [sum_add_distrib,sum_boole,show {i ∈ range w.n | 0 < i ∧ i ≤ w.a}=Ico 1 (w.a+1) by
    ext i; simp; omega,Nat.card_Ico,sum_ite_eq']
  simp [show w.n-1<w.n by omega]

theorem count_low : ∑ i ∈ range w.n, w.low i = w.e := by
  have := h.wide
  have e : ∀ i, w.low i =
      (if i=w.n-2 then (w.e+1)/2 else 0) + (if i=w.n-1 then w.e/2 else 0) := by
    intro i
    unfold Choice.low
    split_ifs <;> omega
  simp_rw [e]
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (mem_range.mpr (by omega)),
    ite_eq_left (mem_range.mpr (by omega))]
  omega

theorem balance (i : ℕ) (a : i < w.n) :
    (w.high k i-w.low i)+w.low i+w.shortened i = k+w.raised i := by
  have := (h.bounds i a).2.2
  rw [Nat.sub_add_cancel (by omega)]
  have := h.bit
  have := h.depth
  have := h.rise
  have := h.alone
  unfold Choice.high Choice.shortened Choice.raised
  split_ifs <;> omega

theorem mass : ∑ i ∈ range w.n, (w.high k i-w.low i) = w.used k := by
  have u := sum_congr (s₁:=range w.n) rfl (fun i j => h.balance i (mem_range.mp j))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,h.count_low,h.count_cut,h.count_high,
    sum_const,card_range,smul_eq_mul] at u
  unfold Choice.used
  omega

theorem filled (x z : ℤ) :
    Filled (band x z w.n w.low (w.high k)) (pt x (w.high k 0-1:ℤ) z)
      (pt (x+w.n-1) (w.high k (w.n-1)-1:ℤ) z) (w.used k) := by
  rw [← h.mass]
  exact h.traverse x z

end Valid

end HP3D.Profile.Runs.Depth
