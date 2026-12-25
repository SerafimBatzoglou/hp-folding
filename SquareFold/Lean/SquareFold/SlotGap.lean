module

public import SquareFold.SwingOwners

/-! Charge Y units represented by isolated Y sites to their preceding
X heads whenever the Y unit is itself the next label of an isolated X. -/
@[expose] public section
namespace SquareFold.Units.Arc
open SquareHP Cuts Swing
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {x y z h k : ℤ}

def labelAt (rev : Bool) (B : Finset (Idx w)) (y : ℤ) :=
  -1-rep (Y rev B) (-1-y)

def occupied (rev : Bool) (A B : Finset (Idx w)) :=
  (X rev (isolated B A)).image (labelAt rev B)

theorem label_data (m : y ∈ X rev (isolated B A)) :
    labelAt rev B y ∈ armB rev B ∧ (labelAt rev B y = y ∨ labelAt rev B y = y+2) := by
  have a : y ∈ X rev B := Finset.image_mono _ (Finset.filter_subset _ _) m
  have b : -1-y ∈ Y rev B := reflected.mpr (by simpa using a)
  unfold labelAt
  refine ⟨Finset.mem_image_of_mem _ (rep_mem b),?_⟩
  unfold rep
  split <;> omega

theorem occupied_count (rev : Bool) (A B : Finset (Idx w)) :
    (isolated B A).card ≤ 2*(occupied rev A B).card := by
  have sub : X rev (isolated B A) ⊆ occupied rev A B ∪
      (occupied rev A B).image (fun i => i-2) := by
    intro y m
    have p : labelAt rev B y ∈ occupied rev A B := Finset.mem_image_of_mem _ m
    rcases (label_data m).2 with e|e
    · exact Finset.mem_union_left _ (e ▸ p)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,p,by omega⟩)
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [X_card] at h
  have := Finset.card_image_le (s := occupied rev A B) (f := fun i => i-2)
  omega

theorem marked_gap (d : Disjoint A B) (s : EvenSpace (X rev B))
    (a : y ∈ X rev (isolated B A)) (b : z ∈ X rev (isolated B A))
    (i : labelAt rev B y = h) (j : labelAt rev B z = k)
    (hy : h ∈ armB rev B) (hz : k ∈ liveLabels rev A B) (n : h ≠ k) :
    ∃ u ∈ armA rev A, between y u z := by
  obtain ⟨t,f⟩ := Finset.mem_filter.mp hz
  obtain ⟨v,hv⟩ := Finset.card_pos.mp f
  obtain ⟨iso,own⟩ := Finset.mem_filter.mp hv
  let w' := coord rev v
  have site : w' ∈ X rev (isolated A B) := Finset.mem_image_of_mem _ iso
  have atX : w' ∈ X rev A := Finset.image_mono _ (Finset.filter_subset _ _) site
  let u := rep (X rev A) w'
  have head : u ∈ armA rev A := rep_mem atX
  refine ⟨u,head,?_⟩
  have off : -1-w' ∉ heads (Y rev B) := by
    intro g
    have p : w' ∈ X rev B := by simpa using reflected.mp (head_mem g)
    exact (sep_coord d site p).1 rfl
  have m : predecessor (heads (Y rev B)) (-1-w') = -1-k := by
    change -1-predecessor (heads (Y rev B)) (-1-w') = k at own
    omega
  have ord := next_order (reflected.mp t) (reflected.mp hy) m off (by omega)
  have yy := (label_data a).2
  have zz := (label_data b).2
  have distinct : y ≠ z := fun e => n (i.symm.trans ((congrArg (labelAt rev B) e).trans j))
  have parity := s y (Finset.image_mono _ (Finset.filter_subset _ _) a)
    z (Finset.image_mono _ (Finset.filter_subset _ _) b)
  have w1 := sep_coord d site (label_site hy)
  have w2 := sep_coord d site (label_site t)
  have w3 := sep_coord d.symm a atX
  have w4 := sep_coord d.symm b atX
  have u1 := sep_coord d.symm a (head_mem head)
  have u2 := sep_coord d.symm b (head_mem head)
  have uw : u = w' ∨ u = w'-2 := by unfold u rep; split <;> omega
  unfold between at *
  omega

end SquareFold.Units.Arc
