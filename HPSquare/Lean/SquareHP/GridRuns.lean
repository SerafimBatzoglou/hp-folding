module

public import SquareHP.OuterLanes
public import SquareHP.ClockRun

/-! Horizontal and vertical segments with ordered bounds. A concatenation
    keeps both closed supports and counts the common point only once. -/
@[expose] public section
namespace SquareHP.Draw

def horiz (a b y : ℤ) (p : Site) := p.2 = y ∧ a ≤ p.1 ∧ p.1 ≤ b
def vert (x a b : ℤ) (p : Site) := p.1 = x ∧ a ≤ p.2 ∧ p.2 ≤ b

namespace Run
variable {a b : ℤ}

theorem eastward (y : ℤ) (h : a ≤ b) :
    Run (a,y) (b,y) ((b-a).toNat+1) (horiz a b y) := by
  have r := bar a b y
  rw [show (b-a).natAbs = (b-a).toNat by omega] at r
  apply r.weaken
  unfold horiz Between
  intros; omega

theorem upward (x : ℤ) (h : a ≤ b) :
    Run (x,a) (x,b) ((b-a).toNat+1) (vert x a b) := by
  apply (eastward x h).transform Prod.swap (fun _ _ eq => by simpa using congrArg Prod.swap eq)
  · intro p q e
    apply neighbor
    have := unit_cases e
    dsimp
    omega
  exact fun _ u => u

theorem connect {x y z : Site} {m n : ℕ} {S T : Site → Prop}
    (r : Run x y (m+1) S) (s : Run y z (n+1) T) (sep : ∀ p, S p → T p → p = y) :
    Run x z (m+n+1) (fun p => S p ∨ T p) :=
  r.glue s sep (fun _ => Or.inl) (fun _ => Or.inr)

end Run
end SquareHP.Draw
