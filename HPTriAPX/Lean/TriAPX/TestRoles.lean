module
public import TriAPX.LevelRoster

/-! The 49 tests in a clause row. Positions 0,24,48 in left-to-right
order are literals. Positions in the disk list use backbone order. -/
@[expose] public section
namespace TriAPX.Formula
open Patch.Dimensions
variable {v n : ℕ}

def testPos : Test → ℕ
  | .inl a => 24*a.val
  | .inr (b,j) => 24*b.val + 1 + j.val

theorem testBound (u : Test) : testPos u < 49 := by
  rcases u with a|⟨b,j⟩ <;> simp only [testPos] <;> omega

theorem testUnique : Function.Injective testPos := by
  rintro (a|⟨b,j⟩) (a'|⟨b',j'⟩) h <;> simp only [testPos] at h
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · omega
  · omega
  have x : b = b' := Fin.ext (by omega)
  have y : j = j' := Fin.ext (by omega)
  rw [x,y]

def testIndex (forward : Bool) (t : Test) : Fin 49 :=
  ⟨if forward then testPos t else 48-testPos t,by have := testBound t; split <;> omega⟩

def testNumber (forward : Bool) : Test ≃ Fin 49 :=
  FiniteRank.number (testIndex forward) (by
    intro a b eq
    have := testBound a
    have := testBound b
    apply testUnique
    have t := congrArg Fin.val eq
    simp only [testIndex] at t
    split at t <;> omega) (by
      simp only [Test,Advance,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin])

variable (F : Formula v n)

def center (i : Fin n) : Test → F.Core
  | .inl a => .inl (F.rootVar i a)
  | .inr t => .inr (i,t)

def shift (i : Fin n) : Test → ℤ
  | .inl a => literalOffset a ((F i).atLit a).positive
  | .inr (b,j) => advanceOffset b j

theorem shiftRange (i : Fin n) (t : Test) :
    -500 ≤ F.shift i t ∧ F.shift i t ≤ 500 := by
  rcases t with a|⟨b,j⟩
  · exact literalRange _ _
  exact advanceRange b j

end TriAPX.Formula
