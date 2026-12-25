module

public import CubicHP.StackDouble

/-! High-bit-first multiplication and division with a running binary quotient. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Scale

open NPComplete.CookLevin Computability Polynomial

def prefixValue (m : ℕ) (x : Tape) (j : ℕ) :=
  m * Wires.value (x.drop (x.length-j))

def extra (m : ℕ) (x : Tape) (j : ℕ) :=
  if (x.drop (x.length-(j+1))).head?.getD false then m else 0

theorem extra_le (m : ℕ) (x : Tape) (j : ℕ) : extra m x j ≤ m := by
  unfold extra
  split <;> omega

theorem advance (m : ℕ) (x : Tape) (j : ℕ) (b : j < x.length) :
    prefixValue m x (j+1) = 2 * prefixValue m x j + extra m x j := by
  unfold prefixValue extra
  rw [drop_value x (x.length-(j+1)),show x.length-(j+1)+1 = x.length-j by omega]
  cases (x.drop (x.length-(j+1))).head?.getD false <;> simp <;> ring

def output (d c z : ℕ) := pairBits (encodeNat (quot d c z)) (unary (rem d c z))

def combine (d c q r v : ℕ) :=
  pairBits (encodeNat (2*q+quot d c (2*r+v))) (unary (rem d c (2*r+v)))

def record (m d c : ℕ) (x : Tape) (j : ℕ) := output d c (prefixValue m x j)

theorem advance_out {d c : ℕ} (p : 0 < d) (h : c ≤ 1) (m : ℕ) (x : Tape) (j : ℕ) :
    let z := prefixValue m x j
    (if decide (0 < x.length-j) then
        combine d c (quot d c z) (rem d c z) (extra m x j)
      else record m d c x j) = record m d c x (j+1) := by
  intro z
  by_cases a : j < x.length
  · have e := shift p h z (extra m x j)
    simp only [show 0 < x.length-j by omega,decide_true,ite_true,record,output,advance m x j a]
    exact congrArg₂ pairBits (congrArg encodeNat e.1.symm) (congrArg unary e.2.symm)
  · simp [record,prefixValue,show x.length-j = 0 by omega,show x.length-(j+1) = 0 by omega]

theorem width {d c : ℕ} (p : 0 < d) (h : c ≤ 1) (m : ℕ) (x : Tape) {j : ℕ}
    (len : j ≤ x.length) :
    (encodeNat (quot d c (prefixValue m x j))).length ≤ j*(1+2*d+m) := by
  induction j with
  | zero =>
    simp [prefixValue,Wires.value,quot]
    rfl
  | succ j ih =>
    rw [advance m x j len,(shift p h _ _).1,Nat.succ_mul j]
    refine (plus_len _ _).trans ?_
    have a := (double_len _).trans (Nat.add_le_add_right (ih (by omega)) 1)
    have b := carry_bound p h (prefixValue m x j) (extra m x j)
    have := extra_le m x j
    omega

end CubicHP.Machine.Stack.Scale
