module

public import CubicHP.StackScale

/-! Both directions of the integer threshold and parameter-bounded powers. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Scale

open NPComplete.CookLevin Computability Polynomial
variable {U R : Type} {k : U → R} {x : U → Tape} {n m : U → ℕ}

theorem limit {d : U → ℕ} (M : Count k x m) (D : Count k x d)
    (pos : ∀ u, 0 < m u) (den : ∀ u, 0 < d u)
    (score : Fast k x (fun u => encodeNat (n u))) (mode : Bool) :
    Fast k x (fun u => encodeNat (Wires.limit mode (m u) (d u) (n u))) := by
  cases mode with
  | false =>
    apply (scaled D M (Count.const _ _ 0) score pos (fun _ => Nat.zero_le _)).congr
    intro u
    simp only [Wires.limit,quot,Wires.value_nat,Nat.sub_zero,Bool.false_eq_true,ite_false]
  | true =>
    apply (scaled M D (Count.const _ _ 1) score den (fun _ => le_rfl)).congr
    intro u
    simp only [Wires.limit,quot,Wires.value_nat,ite_true]

theorem powers (M : Count k x m) (N : Count k x n) (p : ∀ u, 0 < m u)
    (b : Bounds k x (fun u => m u ^ n u)) :
    Count k x (fun u => m u ^ n u) := by
  let s := fun u (i : ℕ) => unary (m u ^ i)
  apply Fast.fold (a := s) N
  · apply (Fast.const k x (unary 1)).congr
    intro u
    simp [s,unary]
  · exact b.range fun u _ e => Nat.pow_le_pow_right (p u) e
  · have a : Count _ _ (fun v : Visit n => m v.1 ^ v.2.val) := Advance.state k x n s
    exact (a.mul (M.atStep (s := s) n)).congr fun _ => (pow_succ _ _).symm

end CubicHP.Machine.Stack.Scale
