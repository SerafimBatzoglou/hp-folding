module

public import FccHP.TwoArms

/-! The clock conclusion for a word index admits a chart centered at a
nearby site of the same marker row. This existential choice allows a
single chart to certify all the senders at a common recipient. -/
@[expose] public section
namespace FccHP.Fold
open Rising Panel
variable {w : Word} {f : Fold w} {N k M J : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {i : Idx w}

def Clocked (f : Fold w) (N k M J : ℕ) (i : Idx w) :=
  ∃ x d v p q l u y t, ∃ a : f.Bounded x d v p q N k M l u,
    i ∈ centers f x d v p l 0 (-2*J) (2*J) ∧
    Successive l u y 0 ∧ Successive l u 0 t ∧
    2*(0-y).toNat ≤ M ∧ 2*(t-0).toNat ≤ M ∧
    Center i ∧ (bonded i).card = 2 ∧ a.Correct y 0 t i ∧
    (Unequal k M i → a.Both y 0 t i)

structure Room (N M J : ℕ) : Prop where
  pos : 1 ≤ J
  rows : 3*M+7 ≤ N
  axial : 2*J+M+4 ≤ N

namespace Bounded
variable (a : f.Bounded x d v p q N k M l u)

include a in
theorem local_clock (space : Room N M J) :
    ∃ F : Finset (Idx w), F.card ≤ tipCost M ∧
      ∀ i ∈ centers f x d v p l 0 (-2*J) (2*J), i ∉ F → f.Clocked N k M J i := by
  have rows := space.rows
  have cols := space.axial
  have hj := space.pos
  have m : Margin N (2*M+5) 0 := by unfold Margin; omega
  obtain ⟨y,h1,k1⟩ := a.nearby_prev m a.toStrip.origin_marker
  obtain ⟨t,h2,k2⟩ := a.nearby_next m a.toStrip.origin_marker
  have c : Corridor N M l u y 0 (-2*J) (2*J) := ⟨h1,by omega,by omega,by omega⟩
  have e : Corridor N M l u 0 t (-2*J) (2*J) := ⟨h2,by omega,by omega,by omega⟩
  have many : 5 ≤ (Finset.Icc (-2*(J : ℤ)) (2*J)).card := by rw [Int.card_Icc]; omega
  obtain ⟨F,bound,check⟩ := a.center_count c e many
  obtain ⟨A⟩ := a.bottom_census c
  obtain ⟨B⟩ := a.top_census e
  refine ⟨F,bound,?_⟩
  intro i h safe
  have good := check _ h safe
  obtain ⟨mid,r⟩ := a.regular_center (by unfold Deep; omega) a.toStrip.origin_marker (by omega) h
  have size := (r.arms mid).1
  exact ⟨x,d,v,p,q,l,u,y,t,a,h,h1,h2,A.width many,B.width many,mid,size,good,a.two_faces good size⟩

include a in
theorem axis_site (j : ℤ) : middle x d v p l 0 j = x+j • v := by
  have m := a.toStrip.origin_marker
  unfold Marker at m
  have u0 := a.slab.high0
  rw [middle,grid,show l 0+1 = 0 by omega,zero_zsmul,zero_zsmul,add_zero,add_zero]

end Bounded
end FccHP.Fold
