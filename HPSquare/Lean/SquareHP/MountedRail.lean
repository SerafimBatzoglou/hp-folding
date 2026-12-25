module

public import SquareHP.RailWindow

/-! Both rails use the same port convention as the mobile block.
    The rank interval excludes the guard links at both ends. -/
@[expose] public section
namespace SquareHP.Draw.Board
variable (B : Board)

def west (l : ℕ) := eastPort (B.inset l) (B.axis l)
def east (l : ℕ) := eastPort (B.S-B.inset l) (B.axis l)

end SquareHP.Draw.Board
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance) {l r : ℕ} {p : Site}

structure MountedCore (l : ℕ) (E : Finset ℕ) (S : Regions) : Prop where
  read : Spelled (A.plan.timer l) E (A.s.guards/2) (A.plan.finish l)
    (A.board.west l) (A.board.east l) S
  room : ∀ r, r ≤ 4 → ∀ p, S r p → A.board.Within l p

theorem rail_strip (h : Size.Program.Block l) (rail : l ≠ 10)
    (a : A.plan.stripAt l (A.s.guards/2) (A.plan.finish l) p) :
    A.board.Within l (A.railMap l p) := by
  have l' : l = 4 ∨ l = 16 := by unfold Size.Program.Block at h; omega
  have z := A.plan.rail_ends rail
  rw [A.scale_eq,show A.plan.size = A.s from rfl] at z
  have b := A.board_good.big
  have k : (A.plan.rise:ℤ) = A.board.w+4 := by
    simp only [Size.Plan.rise,Nat.cast_add,Nat.cast_ofNat]
    rfl
  obtain ⟨x,y,u⟩ := a
  unfold shallow at u
  have m := A.board_good.rail_height (p := A.railMap l p) l'
    (.inl (by dsimp only [railMap,eastbound]; omega))
  rw [Board.Within,Board.inset,ite_eq_right rail]
  refine ⟨?_,?_,m⟩
  all_goals dsimp only [railMap,eastbound,board]; omega

theorem rail_room (h : Size.Program.Block l) (rail : l ≠ 10) (i : r ≤ 4)
    (m : A.railSites l r p) : A.board.Within l p := by
  obtain ⟨q,u,rfl⟩ := m
  by_cases b : shallow A.plan.rise q
  · exact A.rail_strip h rail (A.plan.in_strip A.scaled h i u b)
  obtain ⟨j,v,_,_,w⟩ := A.plan.in_box A.scaled h i u b
  exact A.rail_box h rail v w

theorem mounted_rail (h : Size.Program.Block l) (rail : l ≠ 10) :
    A.MountedCore l ∅ (A.railSites l) := by
  have d := (A.plan.rail_ribbon A.scaled h rail).toEast (A.plan.railShift l) (A.board.axis l)
  refine ⟨⟨(A.plan.rail_order rail).le,_,d,?_,?_⟩,fun _ i _ => A.rail_room h rail i⟩
  · intro r _
    have z := A.plan.rail_ends rail
    rw [A.scale_eq,show A.plan.size = A.s from rfl] at z
    unfold Size.Plan.axisX at z
    have t : A.board.inset l = 200*A.s.unitZ := by rw [Board.inset,ite_eq_right rail]; rfl
    simp only [imageTable,Function.comp_apply,eastbound,point,Board.west,Board.east,t,eastPort,
      Prod.mk.injEq,show A.board.S = (A.plan.S:ℤ) from rfl]
    omega
  intro k _ _ _ r _
  apply neighbor
  dsimp only [imageTable,Function.comp_apply,eastbound,point]
  omega

end SquareHP.Rails.Instance
