module

public import CubicHP.Slack

/-! The connector runs from the output tip of t to the input tip of u.
    Its path omits the two tips, which are already in the padded cores. -/
@[expose] public section
namespace CubicHP.Build

namespace Exterior
def outArm (g m : ℕ) (ts : List Placed) (t u : Placed) : Arm :=
  ⟨true,t.right,t.last+1,exitX m ts t,shelf g,top g m ts t u,lane g ts t⟩

def inArm (g m : ℕ) (ts : List Placed) (t u : Placed) : Arm :=
  ⟨false,u.left,1,entryX ts u,shelf g,top g m ts t u,lane g ts t⟩

def join (g m : ℕ) (ts : List Placed) : Route := fun t u =>
  (outArm g m ts t u).bridge (inArm g m ts t u)

variable {g m : ℕ} {ts : List Placed} {t u : Placed} {S : Set Rail}

theorem paired (n : ts.length = 6*g) (a : t.Legal g m S) (b : u.Legal g m S) :
    (outArm g m ts t u).Pair (inArm g m ts t u) := by
  have hi : shelf g < top g m ts t u :=
    lt_of_lt_of_le (show shelf g < shelf g + 1 by omega)
      (le_add_of_nonneg_right (Int.ediv_nonneg (slack_pos n a b) (by decide)))
  have := ranks n t u
  have := a.low
  have := a.high
  obtain ⟨_,_,_,_⟩ := a.right_bound
  obtain ⟨_,_,_,_⟩ := b.left_bound
  refine ⟨⟨?_,?_,?_,?_,hi⟩,⟨show (0:ℤ) < 1 from by decide,?_,?_,?_,hi⟩,rfl,rfl,rfl,rfl,rfl⟩ <;>
    clear hi <;> simp only [outArm,inArm,exitX,entryX,lane,shelf] <;> omega

theorem link (n : ts.length = 6*g) (a : t.Legal g m S) (b : u.Legal g m S) :
    Connect (join g m ts t u) (padding g m t u) t.stop u.start := by
  have p := paired n a b
  have len : ((join g m ts t u).length : ℤ) =
      (Spell.steps g m t.source u.source : ℤ)-3 := p.length.trans (exact_cost ts a b)
  unfold padding
  have strip (i j : ℕ) (h : (i:ℤ) = j-3) : j-3 = i := by omega
  rw [strip _ _ len]
  exact p.link

end Exterior

end CubicHP.Build
