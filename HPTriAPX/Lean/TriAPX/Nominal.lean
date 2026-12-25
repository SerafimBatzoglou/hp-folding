module
public import TriAPX.Crossed

/-! A word clock independent of the folded contact positions.
Charge at most e per local test replaced by its nominal width. -/
@[expose] public section
namespace TriAPX.RowTests
open Finset
variable {w : Word} {f : Fold w} {P : ContactPair f} {C : Chord P} {e m : ℤ}
    (B : RowTests C e m) {s : ℕ} {a b : Idx w}

def span (i : Fin B.n) := ((B.item i).hi.val : ℤ)-(B.item i).lo.val
def reduction (i : Fin B.n) : ℤ := ((B.edge i).2.val-(B.edge i).1.val-1 : ℕ)

theorem accounting (i : Fin B.n) :
    B.span i - B.reduction i = (B.item i).bypass (B.unit i) := by
  obtain ⟨l,t,r⟩ := B.limits i
  rw [Fin.le_def] at l r
  rw [Fin.lt_def] at t
  unfold span reduction edge LocalUnit.bypass
  unfold edge at l t r
  omega

def nominal (width : ℤ) (a b : Idx w) : ℤ :=
  |(b.val : ℤ)-a.val| -
    ∑ i ∈ B.crossed (min a b) (max a b), (B.span i-width)

theorem discrepancy (ha : B.free a) (hb : B.free b) (width : ℤ) :
    B.skips.elapsed a b - B.nominal width a b =
      ∑ i ∈ B.crossed (min a b) (max a b), ((B.span i-width)-B.reduction i) := by
  have ht := B.skips.duration (B.retained ha) (B.retained hb)
  have l : B.free (min a b) := by rcases min_choice a b with h|h <;> rw [h] <;> assumption
  have r : B.free (max a b) := by rcases max_choice a b with h|h <;> rw [h] <;> assumption
  rw [Skips.saving,B.between l r,sum_image (B.edge_inj.injOn),Nat.cast_sum] at ht
  rw [sum_sub_distrib,nominal,←ht]
  unfold reduction
  ring

theorem error (tail : Tailed w s) (count : B.n ≤ 49) {width : ℤ} (range : 0 ≤ width ∧ width ≤ e)
    (ha : B.free a) (hb : B.free b) :
    |B.skips.elapsed a b - B.nominal width a b| ≤ 49*e := by
  rw [B.discrepancy ha hb]
  let S := B.crossed (min a b) (max a b)
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := S.card • e)
  · apply sum_le_card_nsmul
    intro i _
    have := B.accounting i
    have := ((B.captured tail i).short (B.sized i)).1
    rw [abs_le]
    omega
  have m : S.card ≤ B.n := by simpa using card_le_univ S
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by omega) (by omega)

end TriAPX.RowTests
