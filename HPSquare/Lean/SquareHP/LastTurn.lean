module

public import SquareHP.MobileLeft

/-! With no visit left to avoid, the last westward and eastward
    sweeps are just an extended left return. -/
@[expose] public section
namespace SquareHP.Draw

def lastTurn (a b c y z : ℤ) := mergeSites (leftTurn a c y z) (eastLine a b z)
def returnCost (a b c y z : ℤ) (r : ℕ) := leftCost a c y z r+(b-a).toNat

variable {a b c y z : ℤ}

theorem last_turn (w : c+10 < a) (h : y+10 < z) (l : a < b) :
    Bundle (westPort a y) (eastPort b z) (returnCost a b c y z) (lastTurn a b c y z) := by
  have k : Bundle (eastPort a z) (eastPort b z) (fun _ => (b-a).toNat) (eastLine a b z) := by
    refine ⟨fun _ _ => Run.eastward _ l.le,?_⟩
    unfold eastLine horiz
    intros; omega
  apply (left_return w h).join k
  intro r i s j p u v
  have d := left_room w h i u
  have t := d.2.2.2.2 (le_antisymm d.2.1 v.2.1)
  simp only [eastLine,horiz] at v
  simp only [eastPort,westPort,Prod.ext_iff] at t ⊢
  omega

theorem last_turn_room {x : ℤ} (w : c+10 < x) (g : x < a) (h : y+10 < z) (l : a < b)
    {p : Site} {r : ℕ} (i : r ≤ 4) (v : lastTurn a b c y z r p) :
    (c-2 ≤ p.1 ∧ p.1 < x ∧ y-2 ≤ p.2 ∧ p.2 ≤ z+2) ∨
    horiz x a (y-((r:ℤ)-2)) p ∨ horiz x b (z+((r:ℤ)-2)) p := by
  simp only [lastTurn,mergeSites,leftTurn,eastLine,horiz,vert] at v
  unfold horiz
  omega

end SquareHP.Draw
