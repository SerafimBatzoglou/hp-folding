module

public import CubicHP.WireSplice

/-! Compare low bits first. Each new high bit breaks the tie or preserves the accumulated comparison. -/
@[expose] public section
namespace CubicHP.Wires

open Computability
def value : List Bool → ℕ
  | [] => 0
  | b::t => 2*value t+b.toNat

theorem value_pos (n : PosNum) : value (encodePosNum n) = (n:ℕ) := by
  induction n with
  | one => rfl
  | bit0 n ih => simp [encodePosNum,value,ih,two_mul]
  | bit1 n ih => simp [encodePosNum,value,ih,two_mul]

theorem value_nat (x : ℕ) : value (encodeNat x) = x := by
  have eq (u : Num) : value (encodeNum u) = (u:ℕ) := by
    cases u with
    | zero => rfl
    | pos u => exact value_pos u
  exact (eq _).trans (Num.to_of_nat x)

def digit (bs : List Bool) (i : ℕ) := bs[i]?.getD false

theorem nextDigit (bs : List Bool) (i : ℕ) : digit bs (i+1) = digit bs.tail i := by
  cases bs <;> simp [digit]

theorem decompose (bs : List Bool) :
    value bs = 2 * value bs.tail + (digit bs 0).toNat := by
  cases bs <;> rfl

def advance (c : ℕ) (b previous : Bool) : Bool :=
  if c % 2 = 0 then !b && previous else !b || previous

theorem compare_step (c q : ℕ) (b a : Bool) :
    (q < c/2 ∨ q = c/2 ∧ advance c b a = true) ↔
    (2*q+b.toNat < c ∨ 2*q+b.toNat = c ∧ a = true) := by
  unfold advance
  cases b <;> cases a <;> split <;> simp <;> omega

end CubicHP.Wires
