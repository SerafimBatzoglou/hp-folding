module

public import FccHP.MixEnergy

/-! Retain an explicit mean-square edge gap on all positive orders. -/
@[expose] public section
namespace FccHP.Mix
open Expander
variable {n m c D : ℕ}

theorem pad_edges (hi : m ≤ c*n) (P : Equiv.Perm (Fin m × Fin D)) (f : Fin n → ℚ)
    (a : ℚ) :
    (m:ℚ)*D*gap P (fun y => f (residue hi y)-a) ≤
      (n:ℚ)*(c*D)*gap (pad hi P) f := by
  have h := inject (embed (D := D) hi) (embed_inj hi)
    (fun e => (f (residue hi e.1)-a) - (f (residue hi (P e).1)-a))
    (fun e => f e.1 - f (pad hi P e).1) (fun e => by
      rw [pad_embed,sub_sub_sub_cancel_right]
      rfl)
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,gap] using h

theorem padded (hn : 0 < n) (lo : n ≤ m) (hi : m ≤ c*n) (pos : 0 < D)
    {P : Equiv.Perm (Fin m × Fin D)} (s : Contracts P (1/4)) :
    Bound (pad hi P) (4*c) := by
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero m := ⟨(hn.trans_le lo).ne'⟩
  let : NeZero D := ⟨pos.ne'⟩
  intro f zero
  let a := avg (fun y => f (residue hi y))
  let g := fun y => f (residue hi y)-a
  have t := cover (Fin.castLE lo) (Fin.castLE_injective lo) (residue hi)
    (residue_cast lo hi) f zero a
  rw [Fintype.card_fin,Fintype.card_fin] at t
  have mzero : avg g = 0 := by unfold g a; rw [avg_sub,avg_const,sub_self]
  have r : energy g ≤ 4 * gap P g := walk_gap s g mzero
  have e := pad_edges hi P f a
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < n*D by positivity)
  change (n:ℚ)*energy f ≤ m*energy g at t
  change (m:ℚ)*D * gap P g ≤ _ at e
  linarith only [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α := ℚ) D),
    mul_le_mul_of_nonneg_left r (show (0:ℚ) ≤ m*D by positivity),e]

theorem orders (base : 1 < c) (pos : 0 < D) {P : Powers c D} (s : ∀ t, Contracts (P t) (1/4))
    (hn : 0 < n) : Bound (allSizes base P n) (4*c) := by
  rw [allSizes,dite_eq_left hn]
  exact padded hn (Nat.le_pow_clog base n) (cap base hn) pos (s _)

end FccHP.Mix
