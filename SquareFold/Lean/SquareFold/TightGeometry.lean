module

public import SquareFold.TightExtension
public import SquareFold.CloseAlternative
public import SquareFold.ClosePairBins
public import SquareFold.CloseTriple

/-! The six geometric obligations at target 25 for actual HP words. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {L : ℕ}

theorem close_three_bins (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Near.Low (Sites.board rev D) 12)
    (size : TripleCase (mids rev B).card (units A) L)
    (count : (lengthsX rev A B).length = 3) :
    (free rev A B).card ≤ L := by
  let M := armB rev B
  let K := M.filter fun x => 0 < outX rev A B x
  change (bins M (outX rev A B)).length = 3 at count
  rw [bins,List.length_map,Finset.length_sort] at count
  obtain ⟨u,v,t,_,_,_,e⟩ := Finset.card_eq_three.mp (show K.card = 3 from count)
  have sub : ({u,v,t} : Finset ℤ) ⊆ M := e ▸ (show K ⊆ M from Finset.filter_subset _ _)
  have i : u ∈ M := sub (by simp)
  have j : v ∈ M := sub (by simp)
  have k : t ∈ M := sub (by simp)
  let U := oneBin rev A B u
  let V := oneBin rev A B v
  let T := oneBin rev A B t
  have cover : free rev A B ⊆ U ∪ V ∪ T := by
    intro x m
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨cen,iso⟩ := Finset.mem_inter.mp h
    have own : ownerX rev B p ∈ M := by
      rw [show M = reflect (-1) (heads (Y rev B)) from rfl,reflected,ownerX,sub_sub_cancel]
      exact predecessor_mem ⟨_,reflected.mp i⟩ _
    have ok : ownerX rev B p ∈ K := Finset.mem_filter.mpr
      ⟨own,Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨iso,rfl⟩⟩⟩
    rw [e,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at ok
    rw [Finset.mem_union,Finset.mem_union]
    have has (y : ℤ) (eq : ownerX rev B p = y) : coord rev p ∈ oneBin rev A B y :=
      Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨cen,Finset.mem_filter.mpr ⟨iso,eq⟩⟩)
    rcases ok with q|q|q
    · exact Or.inl (Or.inl (has u q))
    · exact Or.inl (Or.inr (has v q))
    exact Or.inr (has t q)
  exact (Finset.card_le_card cover).trans ((physical s d l r rev).three_bunches z
    (by rw [X_card,center_card]; exact size) (one_bunch s d i) (one_bunch s d j) (one_bunch s d k))

end SquareFold.Swing.Arcs

namespace SquareFold.Units
open Swing.Arcs

theorem tight_geometry : TightGeometry := by
  intro w s t rev sides d z
  have pairs := fun {L} => close_pair_bins (L := L) sides d Finset.subset_union_left Finset.subset_union_right z
  have triples := fun {L} => close_three_bins (L := L) sides d Finset.subset_union_left Finset.subset_union_right z
  refine ⟨?_,?_,?_,?_,?_,close_joint sides d Finset.subset_union_left Finset.subset_union_right z⟩
  · exact fun n a => pairs (L := 13) (.inl ⟨n,a,rfl⟩)
  · exact fun n a => pairs (L := 15) (.inr (.inl ⟨n,a,rfl⟩))
  · exact fun n a => pairs (L := 17) (.inr (.inr ⟨n,a,rfl⟩))
  · exact fun n a => triples (.inr ⟨n,a,rfl⟩)
  exact fun n a => triples (.inl ⟨n,a,rfl⟩)

end SquareFold.Units
