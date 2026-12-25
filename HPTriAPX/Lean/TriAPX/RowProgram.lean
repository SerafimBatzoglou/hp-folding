module
public import TriAPX.CellIntervals

/-! Compute a row from a list of tests in final backbone order.
The extra time at each test is charged to all cells to its right. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
open Finset RowClock

structure Program (P : Dimensions) (C : P.D.Catalog) where
  r : P.Lane
  n : ℕ
  x : Fin n → C.Id
  j : Fin n → ℤ
  valid : ∀ i, 1 ≤ j i ∧ j i ≤ P.cells
  order : ∀ i k, (if r.forward then i < k else k < i) → j i < j k

namespace Program
variable {P : Dimensions} {C : P.D.Catalog} (B : P.Program C)

def t := B.r.i-1
def len := B.r.duration + ∑ i, Lane.excess P (B.x i)
def width (i : Fin B.n) : ℤ := (C.text (B.x i)).s
def past (i : Fin B.n) := ∑ k ∈ prior B.r.forward i, Lane.excess P (B.x k)
def offset (i : Fin B.n) := B.r.cell (B.j i) + B.past i
def start (S : P.Rail) (i : Fin B.n) := S.rowBase B.t +
  if B.r.forward then B.len-B.offset i-B.width i else B.offset i

theorem time : B.t < P.q := by have := B.r.valid; unfold t; omega

theorem positive : 0 < B.len := add_pos_of_pos_of_nonneg B.r.durationPos
  (sum_nonneg fun _ _ => Lane.extraNonneg _)

theorem paid (i : Fin B.n) {s : Finset (Fin B.n)}
    (h : insert i (prior B.r.forward i) ⊆ s) :
    B.past i+B.width i-2*P.port ≤ ∑ k ∈ s, Lane.excess P (B.x k) := by
  have z : i ∉ prior B.r.forward i := by simp [prior]
  have v := sum_le_sum_of_subset_of_nonneg h
    (f := fun k => Lane.excess P (B.x k)) (fun _ _ _ => Lane.extraNonneg _)
  rw [sum_insert z] at v
  change B.width i-2*P.port+B.past i ≤ _ at v
  omega

theorem inside (i : Fin B.n) :
    0 < B.offset i ∧ B.offset i+B.width i < B.len := by
  have := B.paid i (subset_univ _)
  have := B.r.cellFits (B.valid i)
  have pos : 0 ≤ B.past i := sum_nonneg (fun _ _ => Lane.extraNonneg _)
  unfold offset len
  omega

theorem gap (i k : Fin B.n) (h : if B.r.forward then i < k else k < i) :
    B.offset i+B.width i < B.offset k := by
  have mon : insert i (prior B.r.forward i) ⊆ prior B.r.forward k := by
    intro a p
    simp only [mem_insert,prior,mem_filter,mem_univ,true_and] at p ⊢
    split_ifs at h p ⊢ <;> omega
  have v : B.past i+B.width i-2*P.port ≤ B.past k := B.paid i mon
  have := B.r.cellGap (B.order i k h)
  unfold offset
  omega

theorem fits (S : P.Rail) (i : Fin B.n) :
    S.rowBase B.t < B.start S i ∧ B.start S i+B.width i < S.rowBase B.t+B.len := by
  have := B.inside i
  unfold start
  split <;> omega

theorem reverse (S : P.Rail) (i k : Fin B.n) (lt : i < k) :
    B.start S k+B.width k < B.start S i := by
  unfold start
  split
  · rename_i h
    have := B.gap i k (by simpa only [h,ite_true])
    omega
  rename_i h
  have := B.gap k i (by simpa only [h,ite_false])
  omega

end Program
end TriAPX.Patch.Dimensions
