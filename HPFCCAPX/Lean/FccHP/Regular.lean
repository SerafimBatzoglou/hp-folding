module

public import FccHP.Arms
public import FccHP.Boundary

/-! The local word tests needed for marker isolation. The excluded
indices are explicit functions of the word and half-length k. -/
@[expose] public section
namespace FccHP
variable {w : Word} {i j t : Idx w} {k : ℕ}

structure Regular (k : ℕ) (i : Idx w) : Prop where
  arms : Center i → (bonded i).card = 2 ∧ ∀ j ∈ bonded i, LongTip k j
  length : Tip i → LongTip k i

open scoped Classical in
noncomputable def rowSeeds (w : Word) (k : ℕ) :=
  prefixSeeds w 512 ∪ Finset.univ.filter (fun i : Idx w => ¬ Regular k i)

theorem prefix_subset_row (w : Word) (k : ℕ) : prefixSeeds w 512 ⊆ rowSeeds w k :=
  Finset.subset_union_left

open scoped Classical in
theorem regular_of_out (e : i ∉ rowSeeds w k) : Regular k i := by
  by_contra n
  exact e (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩))

theorem bonded_unique (a : Center i) (b : Center j)
    (u : t ∈ bonded i) (v : t ∈ bonded j) (h : Tip t) : i = j := by
  obtain ⟨m,l⟩ := Finset.mem_filter.mp u
  have r := (Finset.mem_filter.mp v).2
  obtain ⟨s,g⟩ := Finset.card_pos.mp (show 0 < (alt t).card by rw [show (alt t).card = 1 from h]; decide)
  obtain ⟨e,n⟩ := mem_alt.mp g
  have ne : s ≠ i := fun k => n ((mem_hs.mp m).trans (by rw [k,mem_hs.mp a.1]))
  have ne' : s ≠ j := fun k => n ((mem_hs.mp m).trans (by rw [k,mem_hs.mp b.1]))
  have l1 : s.val ≠ i.val := fun r => ne (Fin.ext r)
  have l2 : s.val ≠ j.val := fun r => ne' (Fin.ext r)
  unfold Along at *
  apply Fin.ext
  omega

theorem arms_count (I : Finset (Idx w)) (h : ∀ i ∈ I, Center i ∧ Regular k i) :
    (I.biUnion bonded).card = I.card*2 := by
  have disj : (I : Set (Idx w)).PairwiseDisjoint bonded := by
    apply Finset.pairwiseDisjoint_iff.mpr
    rintro i hi j hj ⟨t,g⟩
    obtain ⟨a,b⟩ := Finset.mem_inter.mp g
    obtain ⟨c,r⟩ := h _ hi
    exact bonded_unique c (h _ hj).1 a b ((r.arms c).2 _ a).one
  rw [Finset.card_biUnion disj]
  exact (Finset.sum_congr rfl (fun i a => ((h i a).2.arms (h i a).1).1)).trans
    (by rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id])

namespace Fold
variable {f : Fold w} {x y : Site} {N : ℕ}

def RegularBox (f : Fold w) (x : Site) (N k : ℕ) :=
  ∀ i, f.pos i ∈ box (3*N+4) x → Regular k i

theorem single_tip (h : f.marks x = {y}) : ∃ i : Idx w, f.pos i = x ∧ Tip i := by
  have m : y ∈ f.marks x := by rw [h]; exact Finset.mem_singleton_self _
  obtain ⟨i,rfl,_⟩ := f.mem_marks.mp m
  exact ⟨i,rfl,by rw [Tip,← f.marks_card i,h,Finset.card_singleton]⟩

/-- Pull a family of distinct occupied sites back to their word indices. -/
theorem index_set (f : Fold w) {α : Type} (S : Finset α) (g : α → Site)
    (inj : Set.InjOn g S) (occ : ∀ a ∈ S, ∃ i, f.pos i = g a) :
    ∃ I : Finset (Idx w), I.card = S.card ∧ ∀ i ∈ I, ∃ a ∈ S, f.pos i = g a := by
  let I := Finset.univ.filter fun i => f.pos i ∈ S.image g
  have hit (i : Idx w) (h : i ∈ I) : f.pos i ∈ S.image g := (Finset.mem_filter.mp h).2
  have eq : I.image f.pos = S.image g := by
    ext z
    constructor
    · intro h
      obtain ⟨i,e,rfl⟩ := Finset.mem_image.mp h
      exact hit _ e
    · intro h
      obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i,r⟩ := occ a m
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [r]; exact h⟩,r⟩
  refine ⟨I,?_,?_⟩
  · rw [← Finset.card_image_of_injective I f.unique,eq,Finset.card_image_of_injOn inj]
  · intro i a
    obtain ⟨t,l,r⟩ := Finset.mem_image.mp (hit i a)
    exact ⟨t,l,r.symm⟩

end Fold
end FccHP
