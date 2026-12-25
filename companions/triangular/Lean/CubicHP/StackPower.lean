module

public import CubicHP.StackArithmetic

/-! Boolean selection and repeated doubling with an explicit bound on the resulting power. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial
variable {U R : Type} {k : U → R} {x : U → Tape} {n m : U → ℕ}

namespace Count
theorem eq (a : Count k x n) (b : Count k x m) :
    Fast k x (fun u => [decide (n u = m u)]) := by
  apply ((a.le b).guard (b.le a) (Fast.const k x [false])).congr
  intro u
  rcases lt_trichotomy (n u) (m u) with h|h|h
  · simp [h.le,h.ne,Nat.not_le.mpr h]
  · simp [h]
  · simp [h.ne',Nat.not_le.mpr h]

theorem choose {d : U → Bool} (h : Fast k x (fun u => [d u]))
    (a : Count k x n) (b : Count k x m) :
    Count k x (fun u => if d u then n u else m u) := by
  apply (h.guard a b).congr
  intro u
  dsimp only
  split <;> rfl

theorem pow2 (h : Count k x n) (bound : Bounds k x (fun u => 2^n u)) :
    Count k x (fun u => 2^n u) := by
  let a := fun (_ : U) (i : ℕ) => unary (2^i)
  apply Fast.fold (a := a) h (Fast.const k x (unary 1))
  · exact bound.range fun _ _ e => Nat.pow_le_pow_right (by decide : 0 < 2) e
  · have g : Count _ _ (fun v : Visit n => 2^v.2.val) := Advance.state k x n a
    exact (g.add g).congr fun _ => by rw [pow_succ,Nat.mul_two]

end Count

end CubicHP.Machine.Stack
