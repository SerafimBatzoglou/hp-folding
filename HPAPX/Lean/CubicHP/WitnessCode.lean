module

public import CubicHP.FieldCodec

/-! Choose the first power of two at least four times the number
    of witness bits. The resulting bit length is less than 64d². -/
@[expose] public section
namespace CubicHP.Witness
open Polynomial Clause Constraint

def width (d : ℕ) := Nat.clog 2 (4*d)
def length (d : ℕ) := 2^width d * 2^width d
theorem lower (d : ℕ) : 4*d ≤ 2^width d := Nat.le_pow_clog (by decide) _

variable {d : ℕ}
theorem width_pos (h : 0 < d) : 0 < width d := Nat.clog_pos (by decide) (by omega)
theorem upper (h : 0 < d) : 2^width d < 8*d := by
  have h' : 2^(width d).pred < 4*d := Nat.pow_pred_clog_lt_self _ (by omega)
  have eq : 2^width d = 2^(width d).pred * 2 := by
    rw [← Nat.pow_succ,Nat.succ_pred_eq_of_pos (width_pos h)]
  omega

theorem length_pos (d : ℕ) : 0 < length d :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem quadratic (h : 0 < d) : length d < 64*(d*d) := by
  have cmp := Nat.mul_lt_mul_of_pos_left (upper h)
    (Nat.pow_pos (n := width d) (by decide : 0 < 2))
  have b := cmp.trans_le (Nat.mul_le_mul_right _ (upper h).le)
  exact b.trans_eq (by rw [show 64=8*8 by rfl]; ac_rfl)

noncomputable def witnessCode (pos : 0 < d) : Codec d (length d) := by
  classical
  let F := GaloisField 2 (width d)
  let : Fintype F := Fintype.ofFinite F
  have card : Fintype.card F = 2^width d :=
    Fintype.card_eq_nat_card.trans (GaloisField.card 2 _ (width_pos pos).ne')
  let label : F ≃ Assignment (width d) :=
    (Fintype.equivOfCardEq (card.trans (Fintype.card_fin _).symm)).trans finFunctionFinEquiv.symm
  exact fieldCodec label pos (lower d)

end CubicHP.Witness
