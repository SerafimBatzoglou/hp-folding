module

public import SquareFold.ArcScan

/-! Split the inner right-label traversal into residue classes.
Recombine it at the original logical test, with identical outer guards. -/
@[expose] public section
namespace SquareFold.Middle.Sparse
open Scan Large
def partRow (k : ℤ) (reject : ChargeTest) (m N L T b a J q : ℤ) : Bool :=
  unequalRow m N L T b a J q ||
    (let W := (T+1)/2
     let M := runCeiling m W (N-a) (L-b)
     let H := firstCapX W (N-a) (L-b)
     let top := q-priorityI m M J q
     decide (H ≤ M) &&
       allBetween 0 top fun r =>
         decide (r % 4 ≠ k) || (pairedFlags N L T b a q (priorityR m M J q) r ||
         allBetween (max 0 ((v L T b a+3)/4-q)) top fun l =>
           reject q (N-a) (L-b) (2*b-L) (4*q+2*m-J) H M l r (N-q-r) (L-q-l)))

def partBand (k : ℤ) (reject : ChargeTest) (lo hi : ℤ) : Filters.Test := fun m N L T b a =>
  let J := j m N L T b a
  let U := surplusCap J
  decide (529 < 12*J ∨ 4*U < v L T b a) ||
    (decide ((T+1)/2 ≤ m ∧ b < a ∧ U/2 ≤ 64) &&
      allBetween (max lo (max 0 ((v L T b a+7)/8))) (min hi (U/2))
        (partRow k reject m N L T b a J))

variable {reject : ChargeTest} {m N L T b a J q lo hi : ℤ}

theorem row_cover (h : ∀ k : ℤ, 0 ≤ k → k ≤ 3 →
    partRow k reject m N L T b a J q = true) :
    chargeRow reject m N L T b a J q = true := by
  unfold chargeRow
  unfold partRow at h
  by_cases z : unequalRow m N L T b a J q = true
  · exact Bool.or_eq_true_iff.mpr (.inl z)
  have p := fun k l u => Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp (h k l u)).resolve_left z)
  apply Bool.or_eq_true_iff.mpr
  right
  refine Bool.and_eq_true_iff.mpr ⟨(p 0 le_rfl (by decide)).1,between_intro ?_⟩
  intro r l u
  have e := between (p (r%4) (by omega) (by omega)).2 l u
  exact (Bool.or_eq_true_iff.mp e).resolve_left (by simp)

theorem part_cover
    (p : partBand 0 reject lo hi m N L T b a = true)
    (r : partBand 1 reject lo hi m N L T b a = true)
    (s : partBand 2 reject lo hi m N L T b a = true)
    (t : partBand 3 reject lo hi m N L T b a = true) :
    band reject lo hi m N L T b a = true := by
  have h : ∀ k : ℤ, 0 ≤ k → k ≤ 3 → partBand k reject lo hi m N L T b a = true := by
    intro k low high
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl
    · exact p
    · exact r
    · exact s
    exact t
  unfold partBand at h
  unfold band
  rcases Bool.or_eq_true_iff.mp (h 0 le_rfl (by decide)) with z|u
  · exact Bool.or_eq_true_iff.mpr (.inl z)
  apply Bool.or_eq_true_iff.mpr
  by_cases z : decide (529 < 12*j m N L T b a ∨ 4*surplusCap (j m N L T b a) < v L T b a) = true
  · exact .inl z
  right
  refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp u).1,between_intro ?_⟩
  intro i l m'
  apply row_cover
  intro k g f
  exact between (Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp (h k g f)).resolve_left z)).2 l m'

end SquareFold.Middle.Sparse
