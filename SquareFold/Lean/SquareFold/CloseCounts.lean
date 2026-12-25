module

public import SquareFold.CloseBlocks

/-! Open, half-open and closed counts at a midpoint boundary.
A closed interval loses at most two centers to give a fully
separated row. A strictly open interval needs no trimming. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near
open Sites (Board)
variable {w : Word} {b : Board w} {U V : Finset ℤ} {top : ℕ}
  {a c d e u s t n : ℤ}

theorem four_span (p : Tight n U) (a : ℤ) : (span U a (a+4)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x i y j
  obtain ⟨m,_,_⟩ := Finset.mem_filter.mp i
  obtain ⟨k,_,_⟩ := Finset.mem_filter.mp j
  rcases lt_trichotomy x y with h|h|h
  · have := (p _ m _ k h).1.1
    omega
  · exact h
  have := (p _ k _ m h).1.1
  omega

theorem strip_left (p : Tight n U) (a c : ℤ) :
    (span U a c).card ≤ (span U (a+4) c).card+1 := by
  have sub : span U a c ⊆ span U (a+4) c ∪ span U a (a+4) := by
    intro x h
    obtain ⟨m,g,l⟩ := Finset.mem_filter.mp h
    simp only [span,Finset.mem_union,Finset.mem_filter,m,true_and]
    omega
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have := four_span p a
  omega

theorem strip_right (p : Tight n U) (a c : ℤ) :
    (span U a (c+1)).card ≤ (span U a (c-3)).card+1 := by
  have sub : span U a (c+1) ⊆ span U a (c-3) ∪ span U (c-3) (c-3+4) := by
    intro x h
    obtain ⟨m,g,l⟩ := Finset.mem_filter.mp h
    simp only [span,Finset.mem_union,Finset.mem_filter,m,true_and]
    omega
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have := four_span p (c-3)
  omega

theorem strip_both (p : Tight n U) (a c : ℤ) :
    (span U a (c+1)).card ≤ (core U a c).card+2 := by
  have eq : span U (a+4) (c-3) = core U a c := by
    ext x
    simp only [span,core,Finset.mem_filter]
    apply and_congr_right
    intro _
    omega
  have := strip_left p a (c+1)
  have := strip_right p (a+4) c
  rw [← eq]
  omega

namespace Frame

theorem half_open (p : Frame b U V u) (z : Low b top) (lo : u ≤ a) (hi : c ≤ u+b.n)
    (many : top+1 ≤ (outside V a c).card) :
    (span U a c).card ≤ top+1 ∧ (span U (a+1) (c+1)).card ≤ top+1 := by
  constructor
  · let A := span U (a+4) c
    have sub : A ⊆ U := Finset.filter_subset _ _
    obtain ⟨D,eq,r,k,l⟩ := p.wrap (s := 4) (t := 1) lo hi sub sub
      (fun _ i => (Finset.mem_filter.mp i).2.1)
      (fun _ i => by have := (Finset.mem_filter.mp i).2; omega)
    have h := z.bound <| Near.single (p.left_row sub) r (strict_two k) l
    have cut : (span U a c).card ≤ A.card+1 := strip_left p.left _ _
    omega
  let A := span U (a+1) (c-3)
  have sub : A ⊆ U := Finset.filter_subset _ _
  obtain ⟨D,eq,r,k,l⟩ := p.wrap (s := 1) (t := 4) lo hi sub sub
    (fun _ i => (Finset.mem_filter.mp i).2.1)
    (fun _ i => by have := (Finset.mem_filter.mp i).2; omega)
  have h := z.bound <| Near.single r (p.left_row sub).up (strict_two l) (k.up _)
  rw [shift_card] at h
  have cut : (span U (a+1) (c+1)).card ≤ A.card+1 := strip_right p.left _ _
  omega

theorem open_closed (p : Frame b U V u) (z : Low b top) (lo : u ≤ a) (hi : e ≤ u+b.n)
    {l k : ℕ} (size : l ≤ (middle V c d).card) (rest : top+1 ≤ l + (outside V a e).card)
    (choice : k = l ∨ k+l = top+1) (pos : 1 ≤ l) (lim : l ≤ top) :
    ((span U a (c+1)).card ≤ k+1 ∨ (span U (d+1) e).card + k ≤ top) ∧
    ((span U (a+1) c).card < k ∨ (span U d (e+1)).card + k ≤ top+2) := by
  have hb : (middle V c d).Nonempty := Finset.card_pos.mp (by omega)
  have hd : (outside V a e).Nonempty := Finset.card_pos.mp (by omega)
  have := strip_both p.left a c
  have := strip_both p.left d e
  constructor
  · by_contra! h
    have bound := p.close_pair z hi (A := core U a c) (C := span U (d+1) e)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) lo (s := 4) (t := 1)
      (fun _ i => (Finset.mem_filter.mp i).2)
      (fun _ i => by have := (Finset.mem_filter.mp i).2; omega)
      (.inl ⟨rfl,rfl⟩) (Finset.card_pos.mp (by omega)) hb (Finset.card_pos.mp (by omega)) hd
    dsimp only at bound
    omega
  by_contra! h
  have bound := p.close_pair z hi (A := span U (a+1) c) (C := core U d e)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) lo (s := 1) (t := 4)
    (fun _ i => by have := (Finset.mem_filter.mp i).2; omega)
    (fun _ i => (Finset.mem_filter.mp i).2)
    (.inr ⟨rfl,rfl⟩) (Finset.card_pos.mp (by omega)) hb (Finset.card_pos.mp (by omega)) hd
  dsimp only at bound
  omega

end Frame
end SquareFold.Swing.Arcs
