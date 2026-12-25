module

public import FccHP.BoardBounds

/-! A strand using one parity of the stack. The endpoint
extremality holds against every other stack strand. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits n p g d : ℕ} {pos : 0 < bits} {G : Grid} {I J : Finset Grid.Key}
  {B u v y : ℤ} {x : Site} {w w' : Word} {S : Strand w} {T : Strand w'}

structure Main (B : ℤ) (G : Grid) (n : ℕ) (I : Finset Grid.Key) (S : Strand w) : Prop where
  range : ∀ k ∈ I, Index B n k
  occupied : S.walk.occupied = G.tiles I
  black : S.walk.black = G.core I
  pairs : ∀ k ∈ I, (G.part k).Present S.walk
  bounded : ∀ x, cart x ∈ S.walk.occupied → Room B x ∧ x.2.1 < 12*B
  ends : ∃ u z d : ℤ, 0 ≤ d ∧ d ≤ 1 ∧ S.start = G.start d u z ∧
    S.finish = G.finish (2*(n:ℤ)+d-2) u z

theorem on_grid {xs : List (Tag (period bits))} (hp : 0 < p)
    (t : Slice pos u d (origin bits p) v xs I) (par : d ≤ 1)
    (range : ∀ k ∈ I, Index (size bits p g) (origin bits p) k) :
    ∃ S : Strand ((seven bits pos).strand xs), Main (size bits p g) (board pos) (origin bits p) I S := by
  obtain ⟨f,pins,occ,blk,ok⟩ := t
  refine ⟨⟨f,_,_,pins⟩,range,occ,blk,ok,?_,?_⟩
  · intro x h
    change cart x ∈ f.occupied at h
    rw [occ] at h
    obtain ⟨i,m,e⟩ := Finset.mem_biUnion.mp h
    exact board_room hp (range _ m) e
  · exact ⟨u,v,d,by omega,by omega,by simp [enter],rfl⟩

namespace Main
variable (a : Main B G n I S) (b : Main B G n J T)

include a in
theorem bounds {y : Site} (h : y ∈ S.walk.occupied) :
    ∃ x, cart x = y ∧ Room B x ∧ x.2.1 < 12*B := by
  have t := h
  rw [a.occupied] at t
  obtain ⟨k,_,s⟩ := Finset.mem_biUnion.mp t
  obtain ⟨x,l,z,rfl⟩ := G.represented s
  exact ⟨_,rfl,a.bounded _ h⟩

include a b in
theorem low (m : cart x ∈ T.walk.occupied) (e : x.2 = S.start.2) :
    S.start.1 ≤ x.1 := by
  obtain ⟨u,v,d,l,r,t,_⟩ := a.ends
  rw [t] at e ⊢
  rw [b.occupied] at m
  obtain ⟨k,h,g⟩ := Finset.mem_biUnion.mp m
  obtain ⟨lo,_⟩ := b.range _ h
  have y : x.2.1 = height d u-1 := congrArg Prod.fst e
  have z := (G.coords g).2.2.1
  exact G.clear_start l r lo (u := u) (v := k.2.1) (z := k.2.2)
    (by rw [show (x.1,_,k.2.2) = x from Prod.ext rfl (Prod.ext y.symm z.symm)]; exact g)

include a b in
theorem high (m : cart x ∈ T.walk.occupied) (e : x.2 = S.finish.2) :
    x.1 ≤ S.finish.1 := by
  obtain ⟨u,v,d,l,r,_,t⟩ := a.ends
  rw [t] at e ⊢
  rw [b.occupied] at m
  obtain ⟨k,h,g⟩ := Finset.mem_biUnion.mp m
  obtain ⟨_,hi,_⟩ := b.range _ h
  have y : x.2.1 = height (2*(n:ℤ)+d-2) u+1 := congrArg Prod.fst e
  have z := (G.coords g).2.2.1
  exact G.clear_finish l r hi (u := u) (v := k.2.1) (z := k.2.2)
    (by rw [show (x.1,_,k.2.2) = x from Prod.ext rfl (Prod.ext y.symm z.symm)]; exact g)

end Main
end FccHP.Stack
