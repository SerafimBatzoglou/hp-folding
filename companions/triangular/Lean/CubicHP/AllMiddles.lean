module

public import CubicHP.TotalMass

/-! Count the maximum possible number of H sites with two covalent H
    neighbors. Include the idle strands and all three supply passes. -/
@[expose] public section
namespace CubicHP.Build
open Spell

def roll (g m : ℕ) : List Strand → Finset ℕ
  | [] => ∅
  | t::ts => ((Finset.range (Graph.triples t)).image fun i => span (t.gates.take i) + 2) ∪
      (roll g m ts).image (skipStrand g m t ts + ·)

theorem roll_bound (g m : ℕ) (ss : List Strand) :
    (roll g m ss).card ≤ (ss.map Graph.triples).sum := by
  induction ss with
  | nil => exact le_rfl
  | cons t ts ih =>
    rw [roll,List.map_cons,List.sum_cons]
    refine (Finset.card_union_le ..).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans ih))
    exact Finset.card_image_le.trans (Finset.card_range _).le

theorem in_roll {g m z : ℕ} {ss pre post : List Strand} {t : Strand} {l r : List ℕ}
    (h : Address g m ss z pre t post l r) : z ∈ roll g m ss := by
  rw [h.strand,h.index]
  have hg := h.gates
  clear h ss z
  induction pre with
  | nil =>
    rw [List.nil_append,roll]
    apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨l.length,Finset.mem_range.mpr ?_,?_⟩
    · rw [Graph.triples,hg,List.length_append]; omega
    · rw [hg,List.take_append_of_le_length le_rfl,List.take_length,offset,zero_add]
  | cons a pre ih =>
    rw [List.cons_append,roll,offset_step g m a t pre post]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,ih,by omega⟩)

noncomputable def mids (w : Word) : Finset (Idx w) := by
  classical
  exact (hs w).filter Middle

theorem mem_mids {w : Word} {i : Idx w} : i ∈ mids w ↔ Middle i := by
  classical
  rw [mids,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

theorem mids_bound (g m : ℕ) (ss : List Strand) :
    (mids (word g m ss)).card ≤ (ss.map Graph.triples).sum := by
  refine (Finset.card_le_card_of_injOn Fin.val ?_
    (Fin.val_injective.injOn)).trans (roll_bound g m ss)
  intro j h
  obtain ⟨_,_,_,_,_,e⟩ := locate_middle (mem_mids.mp h)
  exact in_roll e

theorem graph_mids {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w) :
    (mids (G.word name)).card ≤ 8*g*(K w*M+1) :=
  (mids_bound _ _ _).trans (G.triples_exact name).le

end CubicHP.Build
