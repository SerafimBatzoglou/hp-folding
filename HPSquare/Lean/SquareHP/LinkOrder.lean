module

public import SquareHP.RiseSides

/-! Group each physical row above the wall with its core. For a
    bridge the unique local index is zero. -/
@[expose] public section
namespace SquareHP.Draw.Board
open Rails.Size

def Fits (l r : ℕ) := (Program.Block l ∧ r ≤ 4) ∨ ((l = 9 ∨ l = 15) ∧ r = 0)

def corner (B : Board) (l r : ℕ) := 100*B.Z-↑(l+r)
def ingress (B : Board) (l : ℕ) : Regions := fun r =>
  riser (B.inset l) (B.corner l r) (l+r : ℕ) (B.lift l)
def egress (B : Board) (l : ℕ) : Regions := fun r p => B.ingress l r (reflectAt B.S p)

variable {l r k s : ℕ} {B : Board} (g : B.Good) {p : Site}

theorem Fits.range (a : Fits l r) : 4 ≤ l+r ∧ l+r ≤ 20 := by
  unfold Fits Program.Block at a
  omega

theorem Fits.order (a : Fits l r) (b : Fits k s) (e : l+r ≤ k+s) : l ≤ k := by
  unfold Fits Program.Block at a b
  omega

theorem Fits.unique (a : Fits l r) (b : Fits k s) (e : l+r = k+s) : l = k ∧ r = s := by
  have := a.order b e.le
  have := b.order a e.ge
  omega

theorem west_xy (B : Board) (l r : ℕ) :
    B.west l r = (B.inset l,↑(l+r)+B.lift l) := by
  simp only [west,eastPort,axis,Prod.mk.injEq]
  exact ⟨trivial,by omega⟩

theorem east_xy (B : Board) (l r : ℕ) :
    B.east l r = (B.S-B.inset l,↑(l+r)+B.lift l) := by
  simp only [east,eastPort,axis,Prod.mk.injEq]
  exact ⟨trivial,by omega⟩

include g

theorem Good.corner_order (a : Fits l r) :
    0 < B.corner l r ∧ B.corner l r < 200*B.Z ∧
    200*B.Z ≤ B.inset l ∧ B.inset l ≤ 1200*B.Z ∧ 0 < B.lift l := by
  have := g.size
  have := a.range
  unfold corner inset lift
  split_ifs <;> omega

theorem Good.lift_order (a : Fits l r) (b : Fits k s) (e : l+r ≤ k+s) :
    B.lift l ≤ B.lift k := by
  have := g.size
  have := a.order b e
  unfold Fits Program.Block at a b
  unfold lift
  split_ifs <;> omega

theorem Good.earlier (a : Fits l r) (b : Fits k s) (e : l+r < k+s)
    (u : B.ingress l r p) (v : B.ingress k s p) : False := by
  have t := g.lift_order a b e.le
  exact riser_apart (by unfold corner; omega) (g.corner_order b).2.2.2.2
    (by omega) (by omega) u v

theorem Good.same_ingress (a : Fits l r) (b : Fits k s)
    (u : B.ingress l r p) (v : B.ingress k s p) : l = k ∧ r = s := by
  rcases lt_trichotomy (l+r) (k+s) with h|h|h
  · exact (g.earlier a b h u v).elim
  · exact a.unique b h
  exact (g.earlier b a h v u).elim

end SquareHP.Draw.Board
