module

public import CubicHP.StackCarry

/-! Double a binary integer and add a polynomially bounded unary carry. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Scale

open NPComplete.CookLevin Computability Polynomial

theorem twice (n : ℕ) :
    encodeNat (2*n) = if encodeNat n = [] then [] else false::encodeNat n := by
  unfold encodeNat
  rw [two_mul,Nat.cast_add,Num.bit0_of_bit0]
  cases (n : Num) with
  | zero => rfl
  | pos p =>
    have h : encodeNum (.pos p) ≠ [] := encodePosNum_nonempty p
    rw [ite_eq_right h]
    rfl

theorem double_len (n : ℕ) : (encodeNat (2*n)).length ≤ (encodeNat n).length+1 := by
  rw [twice]
  split <;> simp

theorem plus_len (a b : ℕ) :
    (encodeNat (a+b)).length ≤ (encodeNat a).length + b := by
  induction b with
  | zero => exact le_rfl
  | succ b ih =>
    rw [← Nat.add_assoc,← inc_nat]
    exact (inc_len _).trans (Nat.add_le_add_right ih 1)

variable {U R : Type} {k : U → R} {x : U → Tape} {n m : U → ℕ}

theorem twice_fast (a : Fast k x (fun u => encodeNat (n u))) :
    Fast k x (fun u => encodeNat (2*n u)) := by
  apply ((a.equals []).guard (Fast.const k x []) ((Fast.const k x [false]).append a)).congr
  intro u
  rw [twice]
  by_cases h : encodeNat (n u) = [] <;> simp [h]

theorem plus_fast (a : Fast k x (fun u => encodeNat (n u))) (b : Count k x m) :
    Fast k x (fun u => encodeNat (n u + m u)) := by
  let s := fun u i => encodeNat (n u + i)
  apply Fast.fold (a := s) b a
  · intro r
    obtain ⟨P,c⟩ := a.size r
    obtain ⟨Q,d⟩ := b.bound r
    refine ⟨P+Q,fun u e i hi => ?_⟩
    rw [eval_add]
    exact (plus_len _ _).trans (Nat.add_le_add (c u e) (hi.trans (d u e)))
  · exact (Advance.state k x m s).inc.congr fun _ => inc_nat _

end CubicHP.Machine.Stack.Scale
