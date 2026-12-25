module

public import SquareHP.LinkOrder

/-! Where an approach reaches the slab shared with the programmed
    rows it already lies in the correct band, on both sides. -/
@[expose] public section
namespace SquareHP.Draw.Board
open Rails.Size
variable {B : Board} (g : B.Good) {p : Site} {l r : ℕ}

include g

theorem Good.fixed_height (a : Fits l r) (e : p.2 = ↑(l+r)+B.lift l)
    (d : p.1 ≤ B.inset l ∨ B.S-B.inset l ≤ p.1) : B.tag p = l := by
  have z := g.size
  have t := g.big
  have f := g.fences p.1
  rcases a with ⟨h,i⟩|⟨h,rfl⟩
  · by_cases b : l = 10
    · subst l
      apply g.between
      · apply lt_of_le_of_lt f.2.2.2.1
        norm_num [edge9,lift] at e ⊢
        omega
      apply lt_of_lt_of_le _ f.2.2.2.2.2.1
      norm_num [edge15,lift] at e ⊢
      omega
    have k : l = 4 ∨ l = 16 := by unfold Program.Block at h; omega
    exact (g.rail_height k (p := p) (.inl (by unfold axis; omega))).2
  have ne : l ≠ 10 := by omega
  rw [inset,ite_eq_right ne] at d
  have j : ¬(B.jog ≤ p.1 ∧ p.1 ≤ B.S-B.jog) := by unfold jog; omega
  have j' : ¬(B.jog < p.1 ∧ p.1 < B.S-B.jog) := by omega
  rcases h with rfl|rfl
  · have y : p.2 = B.edge9 := by unfold edge9; omega
    have u : B.base9 p.1 = B.edge9 := ite_eq_right j
    unfold tag
    split_ifs <;> omega
  have y : p.2 = B.edge15 := by unfold edge15; omega
  have u : B.base15 p.1 = B.edge15 := ite_eq_right j'
  unfold tag
  split_ifs <;> omega

theorem Good.ingress_room (a : Fits l r) (b : B.ingress l r p) :
    0 ≤ p.1 ∧ p.1 ≤ B.inset l ∧ 3 < p.2 ∧
      (200*B.Z ≤ p.1 → B.tag p = l) ∧ (p.1 = B.inset l → p = B.west l r) := by
  obtain ⟨d,f,k,_,v⟩ := g.corner_order a
  obtain ⟨u,w,h,_,t,e⟩ := riser_room d (f.trans_le k) v b
  have := a.range
  exact ⟨u,w,by omega,fun x => g.fixed_height a (t (f.trans_le x)) (.inl w),
    fun x => (e x).trans (B.west_xy l r).symm⟩

theorem Good.egress_room (a : Fits l r) (b : B.egress l r p) :
    B.S-B.inset l ≤ p.1 ∧ p.1 ≤ B.S ∧ 3 < p.2 ∧
      (p.1 ≤ B.S-200*B.Z → B.tag p = l) ∧ (p.1 = B.S-B.inset l → p = B.east l r) := by
  obtain ⟨d,f,k,_,v⟩ := g.corner_order a
  obtain ⟨u,w,h,_,t,_⟩ := riser_room d (f.trans_le k) v (p := reflectAt B.S p) b
  dsimp only [reflectAt] at u w h t
  have := a.range
  refine ⟨by omega,by omega,by omega,fun x => g.fixed_height a (t (by omega)) (.inr (by omega)),?_⟩
  intro x
  rw [east_xy]
  exact Prod.ext x (t (by omega))

end SquareHP.Draw.Board
