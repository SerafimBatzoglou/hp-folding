module

public import HP3D.CompactClearBound

/-! Take only four eligible terms before replacing the overlap by its signed lower bound. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Clear

open Paired (Item payment items)
variable {z : ℕ → ℝ} {i j : ℕ} {a b L H : ℝ}

theorem linear (z : ℕ → ℝ) (i j : ℕ) (a b L H S T : ℝ) (ls : List Item) :
    payment z i j a b (L+S) (H+T) ls =
      payment z i j a b L H ls + payment z i j a b S T ls := by
  induction ls with
  | nil => simp [payment]
  | cons r tail ih =>
    simp only [payment,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    unfold Item.pay
    split <;> ring

theorem subset (test : Item → Bool) (ls : List Item)
    (p : ∀ k, 0 ≤ z k) (an : 0 ≤ a) (bn : 0 ≤ b) (l : 0 ≤ L) (h : 0 ≤ H) :
    payment z i j a b L H (ls.filter test) ≤ payment z i j a b L H ls := by
  induction ls with
  | nil => exact le_rfl
  | cons r tail ih =>
    have t : 0 ≤ r.tag.factor a b := by
      cases r.tag <;> first | exact zero_le_one | exact an | exact bn
    have u : 0 ≤ (if r.hi then H else L) := by split <;> assumption
    have w : 0 ≤ r.pay z i j a b L H :=
      mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (p _)) (p _))
        (mul_nonneg u t)
    rw [List.filter_cons]
    split
    · exact add_le_add le_rfl ih
    exact ih.trans (le_add_of_nonneg_left w)

def take (r : Item) :=
  (r.k == 134 && r.l == 124) || ((r.k == 136 || r.k == 137 || r.k == 173) && r.l == 125)

theorem selected (z : ℕ → ℝ) (i j : ℕ) (a b L H : ℝ) :
    payment z i j a b L H (items.filter take) =
      3/4*(z (j+124)*z (i+134)*L +
        z (j+125)*(2*z (i+136)+2*z (i+173)+z (i+137))*H) := by
  change payment z i j a b L H [⟨6,134,124,false,.single⟩,⟨12,136,125,true,.single⟩,
    ⟨6,137,125,true,.single⟩,⟨12,173,125,true,.single⟩] = _
  norm_num [payment,Item.pay,Paired.Tag.factor]
  ring

def rebate (z : ℕ → ℝ) (i j : ℕ) (l : ℝ) :=
  3/4*(1-l)*(z (j+51)*(z 1+z 4)*credit z j 2 + z (j+52)*(z (i+26)+z 4)*credit z j 1)

theorem claim {A B C D E F : ℝ}
    (p : 0 ≤ A) (q : 0 ≤ B) (t : B ≤ C) (s : D ≤ E) (h : 0 ≤ E) (u : 0 ≤ F) :
    F*(A*B*D) ≤ A*C*(F*E) := by
  rw [← mul_assoc F (A*B) D,mul_comm F (A*B),mul_assoc (A*B) F D]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s u) (mul_nonneg p q)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t p) (mul_nonneg u h))

end Clear

end
end HP3D.Profile.Compact
