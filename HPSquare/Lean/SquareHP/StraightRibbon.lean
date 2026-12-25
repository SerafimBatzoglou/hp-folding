module

public import SquareHP.HighClearance

/-! The straight construction simultaneously realizes every spacer
    and every intermediate H rank on an interval with clear joints. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
open Draw
variable (P : Plan) {l a b : ℕ}

def used (l a b : ℕ) := extent (P.placed l) a b

def Draws (l a b : ℕ) :=
  Ribbon (P.timer l) (point (P.timer l)) a b (P.used l a b)

theorem straight_ribbon (H : P.Scaled) (h : Program.Block l) (lt : a < b)
    (cl : P.Clear l a b) : P.Draws l a b := by
  have G := P.straight_shapes l H h
  apply G.join lt
  apply G.clearance (h := P.rise)
  · intro k _ _ r t p u
    exact (P.profile H h t u).1
  · intro k _ _ r t s w p u v
    by_contra off
    obtain ⟨x,e⟩ := (P.profile H h t u).2.1 off
    obtain ⟨y,f⟩ := (P.profile H h w v).2.1 off
    have := P.spaced_slots l x y (by omega)
    omega
  intro i j lo ord hi r t s w p u v
  by_contra tall
  exact P.no_high l H h cl lo ord hi ((P.profile H h t u).2.2 tall)
    ((P.profile H h w v).2.2 tall)

end SquareHP.Rails.Size.Plan
