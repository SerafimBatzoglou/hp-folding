module

public import FccHP.TableRows

/-! Integer multiplicities of successes and failures in the explicit local schedule. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {A : Type} [Fintype A] [DecidableEq A]

variable {B : Type} [Fintype B] [DecidableEq B] {V : Type}

theorem count : Fintype.card (Schedule A B) =
    12 * 2^(3*(Fintype.card A + Fintype.card B + Fintype.card A*Fintype.card B)) := by
  simp only [Schedule,Draw,Masks,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Bit,ZMod.card]
  rw [mul_add,mul_add,pow_add,pow_add, mul_comm 3 (Fintype.card A),mul_comm 3 (Fintype.card B),
    mul_comm 3 (Fintype.card A*Fintype.card B),pow_mul,pow_mul,pow_mul]
  ring

namespace Locations
variable (l : Locations A B V) (R : A × B → Bit) (read : V → Bit)

def failures := Finset.univ.filter fun i =>
  (l.query R i).check (read ∘ (l.query R i).atBit) ≠ true

theorem fraction : (l.failures R read).card / (Fintype.card (Schedule A B) : ℚ) =
    rate R (read ∘ l.left) (read ∘ l.right) (read ∘ l.aux) := by
  rw [← exact_loss,avg,Fintype.expect_eq_sum_div_card,failures,← Finset.sum_boole]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold miss
  split_ifs <;> first | rfl | tauto

theorem satisfied (i : A) (j : B) (u : read ∘ l.left = eval i)
    (v : read ∘ l.right = eval j) (w : read ∘ l.aux = eval (i,j)) (ok : R (i,j) = 1) :
    l.failures R read = ∅ := by
  have h := l.fraction R read
  rw [u,v,w,rate_exact R i j ok] at h
  have pos : (0:ℚ) < Fintype.card (Schedule A B) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_eq_iff pos.ne',zero_mul] at h
  exact Finset.card_eq_zero.mp (by exact_mod_cast h)

theorem violated (d : A) (e : B)
    (bad : R (decode d (read ∘ l.left), decode e (read ∘ l.right)) ≠ 1) :
    Fintype.card (Schedule A B) ≤ 768 * (l.failures R read).card := by
  have h := penalty R d e (read ∘ l.left) (read ∘ l.right) (read ∘ l.aux)
  rw [show err _ _ = 1 from ite_eq_right bad, ← fraction,← mul_div_assoc] at h
  have pos : (0:ℚ) < Fintype.card (Schedule A B) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ pos,one_mul] at h
  exact_mod_cast h

end Locations

end FccHP.Table
