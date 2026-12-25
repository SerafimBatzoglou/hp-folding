module

public import FccHP.UnaryPowers

/-! The protected field numbering is the least nonnegative residue. Compile powers and modular differences in that exact order. -/
@[expose] public section
namespace FccHP.Unary
open Port (endpoint Fast)
open Program NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N t : ℕ}

theorem residue (N : ℕ) [NeZero N] (x : ZMod N) : ((Protect.order N).symm x).val = x.val := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => rfl

theorem value (N : ℕ) [NeZero N] (x : Fin N) : (Protect.order N x).val = x.val := by
  rw [← residue,Equiv.symm_apply_apply]

theorem modPower (N : ℕ) [NeZero N] (x : ZMod N) (k : ℕ) :
    (x^k).val = x.val^k % N := by
  rw [← ZMod.val_natCast, Nat.cast_pow,ZMod.natCast_zmod_val]

theorem difference (N : ℕ) [NeZero N] (x y : ZMod N) :
    (x-y).val = (x.val+N-y.val)%N := by
  have h : y.val ≤ x.val+N := y.val_lt.le.trans (Nat.le_add_left _ _)
  rw [← ZMod.val_natCast,Nat.cast_sub h,Nat.cast_add,ZMod.natCast_self,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,add_zero]

theorem increment (p : Value src n)
    (x : ∀ s, Fin (Protect.prime (n s))) (u : Value src (fun s => (x s).val))
    (l : ∀ s, Fin (n s)) (v : Value src (fun s => (l s).val)) :
    Value src (fun s => (Verifier.increment (x s) (l s)).val) := by
  refine (modPow u v (prime p) (fun _ => NeZero.pos _)).congr ?_
  intro s
  rw [Verifier.increment,modPower,value]

theorem sub (p : Value src n) (x y : ∀ s, ZMod (Protect.prime (n s)))
    (u : Value src (fun s => (x s).val)) (v : Value src (fun s => (y s).val)) :
    Value src (fun s => (x s - y s).val) :=
  (((u.add (prime p)).sub v).mod (prime p)).congr fun _ => (difference _ _ _).symm

end FccHP.Unary
