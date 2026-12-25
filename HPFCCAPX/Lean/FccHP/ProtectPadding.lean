module

public import FccHP.ProtectWitness
public import Mathlib.Algebra.Field.ZMod

/-! Embed p symbols into q slots with p at most q. Decode out-of-range
values by modular reduction and ignore unused blocks. -/
@[expose] public section
namespace FccHP.Protect
variable {p b t : ℕ} [Fact p.Prime]

def order (p : ℕ) [NeZero p] := (ZMod.finEquiv p).toEquiv

def padded (h : p ≤ 2^b) (w : Bits t) : Stream b := fun j =>
  if hj : j.val < p then
    Fin.castLE h ((order p).symm (samples (order p) (message (ZMod p) w) ⟨j.val,hj⟩))
  else 0

def unpack (h : p ≤ 2^b) (r : Stream b) (i : Fin p) :=
  order p (Fin.ofNat p (r (Fin.castLE h i)).val)

theorem unpack_ok (h : p ≤ 2^b) (w : Bits t) (i : Fin p) :
    unpack h (padded h w) i = samples (order p) (message (ZMod p) w) i := by
  let u := samples (order p) (message (ZMod p) w) i
  have e : padded h w (Fin.castLE h i) = Fin.castLE h ((order p).symm u) := by
    simp [padded,i.isLt,u]
  unfold unpack
  rw [e]
  have f : Fin.ofNat p (Fin.castLE h ((order p).symm u)).val = (order p).symm u :=
    Fin.ext (Nat.mod_eq_of_lt ((order p).symm u).isLt)
  rw [f]
  exact (order p).apply_symm_apply u

theorem unpack_bound (h : p ≤ 2^b) (w : Bits t) (r : Stream b) :
    hammingDist (samples (order p) (message (ZMod p) w)) (unpack h r) ≤
      hammingDist (padded h w) r := by
  refine Finset.card_le_card_of_injOn (Fin.castLE h) ?_ (Fin.castLE_injective h).injOn
  intro i a
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun z => ?_⟩
  apply (Finset.mem_filter.mp a).2
  rw [← unpack_ok h w i]
  unfold unpack
  rw [z]

end FccHP.Protect
