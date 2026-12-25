module

public import SquareHP.LinkSites

/-! One pointwise region test on all 17 rows. In the two side
    strips the riser determines the row. Elsewhere only the band
    matters, and the core supplies disjointness within a band. -/
@[expose] public section
namespace SquareHP.Draw.Board
open Rails.Size
variable {B : Board} (g : B.Good) {l k r s : ℕ} {p : Site}

def slab (B : Board) (l r : ℕ) (p : Site) :=
  0 ≤ p.1 ∧ p.1 ≤ B.S ∧ 3 < p.2 ∧
    (p.1 < 200*B.Z → B.ingress l r p) ∧
    (B.S-200*B.Z < p.1 → B.egress l r p) ∧
    (200*B.Z ≤ p.1 → p.1 ≤ B.S-200*B.Z → B.tag p = l)

include g

theorem Good.slab_of (a : Fits l r)
    (m : (B.ingress l r p ∨ B.Within l p) ∨ B.egress l r p) : B.slab l r p := by
  have := g.wide
  have := g.size
  have k := g.corner_order a
  rcases m with (b|b)|b
  · obtain ⟨l,h,y,t,_⟩ := g.ingress_room a b
    exact ⟨l,by omega,y,fun _ => b,by intro; omega,fun e _ => t e⟩
  · obtain ⟨u,w,y,t⟩ := b
    exact ⟨by omega,by omega,y,by intro; omega,by intro; omega,fun _ _ => t⟩
  obtain ⟨l,h,y,t,_⟩ := g.egress_room a b
  exact ⟨by omega,h,y,by intro; omega,fun _ => b,fun _ e => t e⟩

theorem Good.slab_equal (a : Fits l r) (b : Fits k s) (u : B.slab l r p)
    (v : B.slab k s p) : l = k := by
  by_cases w : p.1 < 200*B.Z
  · exact (g.same_ingress a b (u.2.2.2.1 w) (v.2.2.2.1 w)).1
  by_cases e : B.S-200*B.Z < p.1
  · exact (g.same_ingress a b (p := reflectAt B.S p) (u.2.2.2.2.1 e) (v.2.2.2.2.1 e)).1
  exact (u.2.2.2.2.2 (le_of_not_gt w) (le_of_not_gt e)).symm.trans
    (v.2.2.2.2.2 (le_of_not_gt w) (le_of_not_gt e))

theorem Good.sides_apart (a : Fits l r) (b : Fits l s)
    (u : B.ingress l r p) (v : B.egress l s p) : False := by
  have := (g.ingress_room a u).2.1
  have := (g.egress_room b v).1
  have := g.size
  have := g.wide
  have := g.corner_order a
  omega

theorem Good.left_run (a : Fits l r) :
    Run (0,↑(l+r)) (B.west l r) (B.linkCost l+1) (B.ingress l r) := by
  obtain ⟨d,f,k,_,v⟩ := g.corner_order a
  rw [west_xy]
  exact riser_run d (f.trans_le k) v _

theorem Good.right_run (a : Fits l r) :
    Run (B.east l r) (B.S,↑(l+r)) (B.linkCost l+1) (B.egress l r) := by
  have d := ((g.left_run a).reflect B.S).reverse
  rw [east_xy]
  rw [west_xy,show reflectAt B.S (0,↑(l+r)) = (B.S,↑(l+r)) by simp [reflectAt]] at d
  exact d

end SquareHP.Draw.Board
