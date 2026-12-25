module

public import SquareFold.DrawingPivot

/-! The short vertical move shares the previous upper endpoint
between its two rungs. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (point onArms)

def stair (a b c : Site) (ab : Adj a b) (bc : Adj b c)
    (u : a ≠ b) (v : b ≠ c) (w : a ≠ c) : Trail 2 where
  path i := if i = 0 then a else if i = 1 then b else c
  len := by decide
  unique i j _ _ _ _ h := by
    split_ifs at h <;> first | omega | contradiction | exact (u h.symm).elim | exact (v h.symm).elim | exact (w h.symm).elim
  step i _ _ := by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · exact ab
    exact bc

def share : Tile 6 6 2 2 where
  a := stair (0,0) (-1,0) (-1,1) (by decide) (by decide) (by decide) (by decide) (by decide)
  b := stair (0,1) (0,2) (-1,2) (by decide) (by decide) (by decide) (by decide) (by decide)
  x := -1
  y := 1
  startA := rfl
  startB := rfl
  endA := rfl
  endB := rfl
  apart _ _ _ _ _ _ := by
    simp only [stair]
    split_ifs <;> decide
  inA _ _ _ := by
    simp only [stair,free,↓reduceIte]
    split_ifs <;> dsimp only <;> omega
  inB _ _ _ := by
    simp only [stair,free,↓reduceIte]
    split_ifs <;> dsimp only <;> omega
  outA _ _ _ _ h := by
    simp only [stair,free,offset,↓reduceIte] at h ⊢
    split_ifs <;> simp only [ne_eq,Prod.mk.injEq] <;> omega
  outB _ _ _ _ h := by
    simp only [stair,free,offset,↓reduceIte] at h ⊢
    split_ifs <;> simp only [ne_eq,Prod.mk.injEq] <;> omega
  room _ h := by simp only [free,offset,↓reduceIte] at h ⊢; omega

theorem share_pays {R : ℤ} {M : ℤ → Prop} (hr : 4 < R)
    (b : M R) (x : M 2) (y : M (R-2)) :
    Route 6 6 2 2 R M (1+point (R-2-2)) := by
  have v : valid 6 := Or.inr (Or.inl rfl)
  apply Route.one share v v hr
  have hit : share.Earn R M (2,R) := by
    refine ⟨?_,?_,?_,?_,?_,?_,x,b,?_⟩
    all_goals simp only [onArms]
    all_goals try omega
    rw [Tile.place,ite_eq_left le_rfl,Tile.place,ite_eq_right (by omega),sub_self]
    decide
  exact share.with_rung (Or.inl (by decide)) x y {(2,R)} (by simpa using hit)
    (by simp)

end SquareFold.Drawing
