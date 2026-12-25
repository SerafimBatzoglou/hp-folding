module
public import TriAPX.RowBalance

/-! Row i connects consecutive turns i-1 and i. Row q ends
at the first copy of the repeated left turn. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable {P : Dimensions}

structure Lane (P : Dimensions) where
  i : ℕ
  valid : 1 ≤ i ∧ i ≤ P.q
  budget : ℤ
  allowed : budget = 0 ∨ budget = 4

namespace Lane
variable (r : Lane P)

def forward := decide (r.i%2 = 1)
def turnAt (f : Bool) := if f = r.forward then r.i-1 else r.i
def ix (f : Bool) := P.atTurn (r.turnAt f)

theorem sides (f : Bool) : side (r.turnAt f) = f ∧ r.turnAt f ≤ P.q := by
  have := r.valid
  by_cases h : r.i%2 = 1 <;> cases f <;> simp [side,turnAt,forward,h] <;> omega

theorem range (f : Bool) : P.initial f ≤ r.ix f ∧ r.ix f < P.anchors.n f := by
  obtain ⟨a,b⟩ := r.sides f
  have e := P.index (t := r.turnAt f) (j := 0) (by omega) (by
    have := P.counts; unfold copies; split <;> omega)
  rw [a,Nat.add_zero] at e
  exact ⟨e.1,e.2.1⟩

def key (f : Bool) : P.anchors.Key := ⟨f,⟨r.ix f,(r.range f).2⟩⟩
def x (f : Bool) := P.relative f (r.ix f)
def width (f : Bool) := P.stripWidth f (r.ix f)
def left := if r.forward then r.x false+10 else r.x false-r.width false-10
def right := if r.forward then r.x true+r.width true+10 else r.x true-10

theorem margin (f : Bool) : 4 ≤ r.width f ∧ 2*r.width f+10 ≤ P.T := by
  have := P.widthBound f (r.ix f)
  have := P.room
  have := P.terminal
  have := P.allowanceApproach
  have := P.localMin
  unfold width
  omega

theorem feet : |r.left-r.x false| ≤ P.T ∧ |r.right-r.x true| ≤ P.T := by
  have := r.margin true
  have := r.margin false
  rw [abs_le,abs_le]
  unfold left right
  split_ifs <;> omega

end Lane
end TriAPX.Patch.Dimensions
