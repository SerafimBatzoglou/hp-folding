module

public import SquareHP.Hairpin
public import SquareHP.Directions

/-! Extend the lower run of a right turn back to the train.
    Identify exactly which part remains on the inner side. -/
@[expose] public section
namespace SquareHP.Draw

def eastLine (x z y : ℤ) : Regions := fun r => horiz x z (y+((r:ℤ)-2))
def firstTurn (x z c y v : ℤ) :=
  mergeSites (eastLine x z y) (rightTurn z c y v)

variable {x z c y v : ℤ}

theorem turn_from_train (l : x < z) (w : z+10 < c) (h : y+10 < v) :
    Bundle (eastPort x y) (westPort z v) (fun r => (z-x).toNat+rightCost z c y v r)
      (firstTurn x z c y v) := by
  have a : Bundle (eastPort x y) (eastPort z y) (fun _ => (z-x).toNat) (eastLine x z y) := by
    refine ⟨fun _ _ => Run.eastward _ l.le,?_⟩
    unfold eastLine horiz
    intros; omega
  apply a.join (right_return w h)
  intro r i s j p u b
  obtain ⟨q,_,_,_,e⟩ := right_room w h j b
  unfold eastLine horiz at u
  have d := e (le_antisymm u.2.2 q)
  simp only [eastPort,westPort,Prod.ext_iff] at d ⊢
  omega

theorem first_turn_room (l : x < z) (w : z+10 < c) (h : y+10 < v)
    {p : Site} {r : ℕ} (i : r ≤ 4) (a : firstTurn x z c y v r p) :
    eastLine x z y r p ∨
    (z < p.1 ∧ p.1 ≤ c+2 ∧ y-2 ≤ p.2 ∧ p.2 ≤ v+2) ∨ p = westPort z v r := by
  rcases a with b|b
  · exact .inl b
  obtain ⟨q,t,d,g,e⟩ := right_room w h i b
  rcases q.eq_or_lt with eq|lt
  · rcases e eq.symm with rfl|u
    · exact .inl ⟨rfl,l.le,le_rfl⟩
    exact .inr (.inr u)
  exact .inr (.inl ⟨lt,t,d,g⟩)

end SquareHP.Draw
