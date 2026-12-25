module
public import TriAPX.FixedHost

/-! The positive construction takes the first true literal, or the
first literal with a release when the clause is false. -/
@[expose] public section
namespace TriAPX
variable {v n : ℕ}

namespace Clause
variable (c : Clause v) (a : Assignment v)

def pick : Fin 3 :=
  if a c.first.index = c.first.positive then 0
  else if a c.second.index = c.second.positive then 1
  else if a c.third.index = c.third.positive then 2
  else 0

theorem chosen (h : c.trueAt a) : (c.atLit (c.pick a)).trueAt a := by
  unfold trueAt Literal.trueAt at h
  unfold pick
  split_ifs <;> first | assumption | simp_all

theorem fallback (h : ¬c.trueAt a) : c.pick a = 0 ∧ ¬(c.atLit 0).trueAt a := by
  unfold trueAt Literal.trueAt at h
  simp only [not_or] at h
  exact ⟨by simp [pick,h],h.1⟩

end Clause

namespace Formula
open Patch.Dimensions

abbrev Request (n : ℕ) := Fin n × (Test ⊕ Advance)
def lead (i : Fin n) : Request n := (i,.inl (.inl 0))
def testOf : Request n → Test
  | (_,.inl t) => t
  | (_,.inr t) => .inr t

variable (F : Formula v n) (a : Assignment v)

def offsetAt : Request n → ℤ
  | (i,.inl t) => F.shift i t
  | (_,.inr _) => -1

def phase : Request n → ℤ
  | (i,.inl _) => 2*((F i).pick a).val
  | (_,.inr _) => 0

def skip (u : Request n) := decide (u = lead u.1 ∧ ¬(F u.1).trueAt a)
def delta (u : Request n) := F.offsetAt u - 100*F.phase a u

def bit : F.Core → Bool
  | .inl x => a x.val
  | .inr _ => true

def columnBit (c : F.ColumnId) := if c.2 = 1 then F.bit a c.1 else true
def owner (u : Request n) : F.ColumnId := (F.center u.1 (testOf u),1)

theorem offsetBound (u : Request n) : -500 ≤ F.offsetAt u ∧ F.offsetAt u ≤ 500 := by
  rcases u with ⟨i,t|t⟩
  · exact F.shiftRange i t
  simp [offsetAt]

theorem phaseBound (u : Request n) : 0 ≤ F.phase a u ∧ F.phase a u ≤ 4 := by
  rcases u with ⟨i,t|t⟩ <;> simp only [phase] <;> omega

theorem deltaBound (u : Request n) : -900 ≤ F.delta a u ∧ F.delta a u ≤ 500 := by
  have := F.offsetBound u
  have := F.phaseBound a u
  unfold delta
  omega

theorem skip_iff (u : Request n) :
    F.skip a u = true ↔ u = lead u.1 ∧ u.1 ∈ failures F a := by
  simp [skip,failures]

end Formula
end TriAPX
