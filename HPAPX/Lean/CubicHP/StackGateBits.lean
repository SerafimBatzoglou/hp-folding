module

public import CubicHP.StackSeedLimit

/-! Compute the scan gate truth tables and terminal bits by binary suffix access. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Scale

open Computability

theorem shifted (n i : ℕ) : Wires.value ((encodeNat n).drop i) = n / 2^i := by
  induction i with
  | zero => simp [Wires.value_nat]
  | succ i ih =>
    rw [pow_succ,← Nat.div_div_eq_div_mul,← ih,drop_value (encodeNat n) i]
    cases ((encodeNat n).drop i).head?.getD false <;> simp; omega

variable {U R : Type} {k : U → R} {x : U → Tape} {n i : U → ℕ}

theorem parity (h : Fast k x (fun u => encodeNat (n u))) (idx : Count k x i) :
    Fast k x (fun u => [decide (n u / 2^i u % 2 = 0)]) := by
  apply ((h.discard idx).inspect (fun b => !(b.getD false))).congr
  intro u
  rw [← shifted,drop_value]
  cases ((encodeNat (n u)).drop (i u)).head?.getD false <;> simp

theorem shift_zero (h : Fast k x (fun u => encodeNat (n u))) (idx : Count k x i) :
    Fast k x (fun u => [decide (n u / 2^i u = 0)]) := by
  apply ((h.discard idx).compareBits (Fast.const k x [])).congr
  intro u
  simp only [shifted,Wires.value, Nat.le_zero]

theorem advance_gate (h : Fast k x (fun u => encodeNat (n u))) (idx : Count k x i)
    (a b : Bool) : Fast k x (fun u => [Wires.advance (n u / 2^i u) a b]) := by
  apply ((parity h idx).guard (Fast.const k x [!a && b]) (Fast.const k x [!a || b])).congr
  intro u
  by_cases e : n u / 2^i u % 2 = 0 <;> simp [Wires.advance,e]

theorem interpret_gate {a : U → ℕ} (pos : ∀ u, 0 < n u)
    (h : Fast k x (fun u => encodeNat (a u))) (m b : Bool) :
    Fast k x (fun u => [Wires.interpret m (n u) (a u) b]) := by
  cases m
  · exact Fast.const _ _ [b]
  · have z := h.binaryLE (b := fun _ => 0) (Fast.const k x [])
    apply (z.orBits (Fast.const k x [!b])).congr
    intro u
    simp [Wires.interpret,(pos u).ne']

end CubicHP.Machine.Stack.Scale
