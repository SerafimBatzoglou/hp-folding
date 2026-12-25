module

public import SquareFold.BinOrder

/-! Distinct live Y bins have distinct preceding X sites. The isolated
ones inject into live X bins using the next Y head. -/
@[expose] public section
namespace SquareFold.Units.Arc
open SquareHP

def lasts (rev : Bool) {w : Word} (A B : Finset (Idx w)) :=
  (X rev (isolated B A)).image (predecessor (X rev A))

theorem bin_card (R : Finset ℤ) (p : ℤ → ℕ) :
    (bins R p).length = (R.filter fun z => 0 < p z).card := by
  simp [bins]

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {x : ℤ}

theorem last_data (d : Disjoint A B) (ne : (X rev A).Nonempty)
    (i : x ∈ lasts rev A B) : x ∈ X rev A ∧ x+2 ∉ X rev A := by
  obtain ⟨y,m,e⟩ := Finset.mem_image.mp i
  have a : x ∈ X rev A := e ▸ predecessor_mem ne y
  have n : y ∉ X rev A := fun h => (sep_coord d.symm m h).1 rfl
  exact ⟨a,last_coord a e n (sep_coord d.symm m a).2.2.symm⟩

theorem y_bins (d : Disjoint A B) (h : EvenSpace (X rev A)) :
    (lengthsY rev A B).length ≤ (lasts rev A B).card := by
  rw [lengthsY,bin_card]
  let f := fun x : ℤ => predecessor (armA rev A) (x+1)
  apply le_trans _ (Finset.card_image_le (f := f))
  apply Finset.card_le_card
  intro u a
  obtain ⟨i,p⟩ := Finset.mem_filter.mp a
  obtain ⟨j,b⟩ := Finset.card_pos.mp p
  obtain ⟨m,e⟩ := Finset.mem_filter.mp b
  have y : coord rev j ∈ X rev (isolated B A) := Finset.mem_image_of_mem _ m
  have n : coord rev j ∉ X rev A := fun k => (sep_coord d.symm y k).1 rfl
  have ne : (X rev A).Nonempty := ⟨_,head_mem i⟩
  refine Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ y,?_⟩
  exact (sub_owner h (predecessor_mem ne _) rfl n
    (show armA rev A ⊆ X rev A from fun _ z => head_mem z) ⟨_,i⟩).symm.trans e

theorem last_between {z : ℤ} (d : Disjoint A B) (ne : (X rev A).Nonempty)
    (i : x ∈ lasts rev A B) (j : z ∈ lasts rev A B)
    (a : x ∈ X rev (isolated A B)) (b : z ∈ X rev (isolated A B)) (n : x ≠ z) :
    between x (follow (X rev B) x) z := by
  obtain ⟨y,m,e⟩ := Finset.mem_image.mp i
  have t : y ∉ X rev A := fun h => (sep_coord d.symm m h).1 rfl
  refine follow_between (fun p => (sep_coord d a p).1 rfl) (fun p => (sep_coord d b p).1 rfl)
    (fun _ p => ⟨(sep_coord d a p).2.2,(sep_coord d b p).2.2⟩)
    (Finset.image_mono _ (Finset.filter_subset _ _) m) ?_
  exact next_order (e ▸ predecessor_mem ne _) (last_data d ne j).1 e t n

theorem x_bins (d : Disjoint A B) (ne : (X rev A).Nonempty) :
    (lasts rev A B ∩ X rev (isolated A B)).card ≤ (lengthsX rev A B).length := by
  rw [lengthsX,bin_card]
  apply Finset.card_le_card_of_injOn (follow (X rev B))
  · intro x m
    obtain ⟨i,a⟩ := Finset.mem_inter.mp m
    change follow (X rev B) x ∈ (armB rev B).filter (fun y => 0 < outX rev A B y)
    obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨y,m,_⟩ := Finset.mem_image.mp i
    have k : y ∈ X rev B := Finset.image_mono _ (Finset.filter_subset _ _) m
    have u : -1-y ∈ Y rev B := reflected.mpr (by rwa [show -1-(-1-y)=y by omega])
    have p : (heads (Y rev B)).Nonempty := ⟨_,rep_mem u⟩
    refine Finset.mem_filter.mpr ⟨?_,Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨h,rfl⟩⟩⟩
    rw [armB,reflected,follow,sub_sub_cancel]
    exact predecessor_mem p _
  intro x m z k e
  obtain ⟨i,a⟩ := Finset.mem_inter.mp m
  obtain ⟨j,b⟩ := Finset.mem_inter.mp k
  by_contra n
  have u := last_between d ne i j a b n
  have v := last_between d ne j i b a (Ne.symm n)
  rw [e] at u
  unfold between at u v
  omega

end SquareFold.Units.Arc
