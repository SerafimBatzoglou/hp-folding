module

public import CubicHP.WireDigits

/-! Numeric comparison against a fixed constant without duplicating previous circuit layers. -/
@[expose] public section
namespace CubicHP.Wires

open Clause
namespace Device
variable {X : Type}

def constant (x : X) (b : Bool) := last (Expr.lit x (flag (b = true)))

@[simp] theorem constant_run (x : X) (b : Bool) (z : X → Bit) :
    (constant x b).run z = b := by cases b <;> rfl

def scan (x : X) : ℕ → (ℕ → Device X) → ℕ → Device X → Device X
  | 0, _, c, a => if c = 0 then a else constant x true
  | n+1, f, c, a =>
    scan x n (fun i => f (i+1)) (c/2) (join (advance c) (f 0) a)

theorem scanned (x : X) (n : ℕ) (f : ℕ → Device X) (c : ℕ) (a : Device X)
    (z : X → Bit) (bs : List Bool) (len : bs.length ≤ n)
    (good : ∀ i < n, (f i).run z = digit bs i) :
    (scan x n f c a).run z = true ↔ value bs < c ∨ value bs = c ∧ a.run z = true := by
  induction n generalizing f c a bs with
  | zero =>
    have e : bs = [] := List.length_eq_zero_iff.mp (by omega)
    subst bs
    by_cases h : c = 0
    · simp [scan,h,value]
    · simp [scan,h,value,show 0 < c by omega]
  | succ n ih =>
    rw [scan,ih _ _ _ bs.tail (by simp; omega)
      (fun i hi => (good _ (by omega)).trans (nextDigit bs i))]
    simp only [join,good 0 (Nat.succ_pos _)]
    rw [compare_step,← decompose]

theorem scan_cost (x : X) (n : ℕ) (f : ℕ → Device X) (c : ℕ) (a : Device X)
    (b : ℕ) (h : ∀ i < n, (f i).cost ≤ b) :
    (scan x n f c a).cost ≤ a.cost+1+n*(b+1) := by
  induction n generalizing f c a with
  | zero =>
    rw [scan]
    split
    · omega
    · change 1 ≤ _
      omega
  | succ n ih =>
    rw [scan]
    apply (ih _ _ _ (fun i hi => h _ (by omega))).trans
    simp only [join,Nat.succ_mul]
    have := h 0 (Nat.succ_pos _)
    omega
end Device

end CubicHP.Wires
