module

public import SquareHP.RailBoard

/-! Sufficient inequalities for the two rail interiors and the
    translated mobile rectangle, including full bridge heights. -/
@[expose] public section
namespace SquareHP.Draw.Board
variable {B : Board} (g : B.Good) {l : ℕ} {p : Site}

def flank (B : Board) (x : ℤ) := x < B.jog ∨ B.S-B.jog < x
def radius (B : Board) (l : ℕ) := if l = 4 then 25*B.Z else 75*B.Z
def mobileBase (B : Board) := 25*B.Z+3000*B.w+12

include g

theorem Good.size : 1000 < B.Z ∧ 0 < B.w := by
  have := g.fine
  have := g.big
  omega

theorem Good.fences (x : ℤ) :
    3 < B.mid9 ∧ B.mid9 ≤ B.base9 x ∧ B.base9 x ≤ B.cap9 x ∧ B.cap9 x ≤ B.edge9 ∧
    B.edge9 < B.edge15 ∧ B.edge15 ≤ B.base15 x ∧ B.base15 x ≤ B.cap15 x ∧
    B.cap15 x ≤ B.mid15 := by
  have := g.size
  simp only [base9,cap9,base15,cap15,mid9,mid15,edge9,edge15,lift]
  norm_num
  split_ifs <;> omega

theorem Good.above (h : B.cap15 p.1 < p.2) : B.tag p = 16 := by
  have := g.fences p.1
  unfold tag
  split_ifs <;> omega

theorem Good.between (a : B.cap9 p.1 < p.2) (b : p.2 < B.base15 p.1) :
    B.tag p = 10 := by
  have := g.fences p.1
  unfold tag
  split_ifs <;> omega

theorem Good.rail_height (rail : l = 4 ∨ l = 16)
    (u : (B.axis l-2*B.w ≤ p.2 ∧ p.2 ≤ B.axis l+2*B.w) ∨
      (B.flank p.1 ∧ B.axis l-(B.radius l+2*B.w) ≤ p.2 ∧
        p.2 ≤ B.axis l+(B.radius l+2*B.w))) :
    3 < p.2 ∧ B.tag p = l := by
  have := g.size
  have := g.big
  have d := g.fences p.1
  rcases rail with rfl|rfl
  · have k : 3 < p.2 ∧ p.2 < B.base9 p.1 := by
      rcases u with a|⟨f,a,b⟩
      · have z := d.2.1
        norm_num [axis,mid9,edge9,lift] at a z
        omega
      have h : ¬(B.jog ≤ p.1 ∧ p.1 ≤ B.S-B.jog) := by unfold flank at f; omega
      rw [base9,ite_eq_right h]
      norm_num [axis,radius,lift,edge9] at a b ⊢
      omega
    exact ⟨k.1,ite_eq_left k.2⟩
  have k : B.cap15 p.1 < p.2 := by
    rcases u with a|⟨f,a,b⟩
    · have z := d.2.2.2.2.2.2.2
      norm_num [axis,mid15,edge15,lift] at a z
      omega
    have h : ¬(B.jog ≤ p.1 ∧ p.1 ≤ B.S-B.jog) := by unfold flank at f; omega
    rw [cap15,ite_eq_right h]
    norm_num [axis,radius,lift,edge15] at a ⊢
    omega
  exact ⟨by omega,g.above k⟩

theorem Good.in_mobile (x : 1200*B.Z ≤ p.1) (z : p.1 ≤ B.S-1200*B.Z)
    (l : B.mobileBase < p.2) (u : p.2 < B.mobileBase+100*B.Z) : B.Within 10 p := by
  have := g.size
  have h : B.jog < p.1 ∧ p.1 < B.S-B.jog := by unfold jog; omega
  unfold mobileBase at l u
  refine ⟨x,z,by omega,g.between ?_ ?_⟩
  · rw [cap9,ite_eq_left h]
    norm_num [mid9,edge9,lift]
    omega
  rw [base15,ite_eq_left h]
  norm_num [mid15,edge15,lift]
  omega

end SquareHP.Draw.Board
