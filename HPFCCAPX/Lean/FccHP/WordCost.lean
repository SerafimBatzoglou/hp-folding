module

public import FccHP.Enclosed

/-! Compositional bound on the word-only seeds. The cost counts
exceptional centers, independently of the length of the insertions. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}

structure WordCost (L : Alphabet q k M) (u : Word) (m : ℕ) : Prop where
  ends : EndsP u
  checks : ∀ {w : Word} {o : ℕ}, Enclosed w o u →
    ∀ i : Idx w, o ≤ i.val → i.val < o+u.length → Checked k M i
  exceptions : ∀ {w : Word} {o : ℕ}, Enclosed w o u →
    ∃ E : Finset (Idx w), E.card ≤ m ∧
      ∀ i : Idx w, o ≤ i.val → i.val < o+u.length → Center i → i ∉ E → L.Programmed i

namespace WordCost

theorem append (a : WordCost L u m) (b : WordCost L v n) : WordCost L (u++v) (m+n) := by
  refine ⟨EndsP.append a.ends b.ends,?_,?_⟩
  · intro w o h i lo hi
    rw [List.length_append] at hi
    by_cases left : i.val < o+u.length
    · exact a.checks (h.left b.ends) _ lo left
    · exact b.checks (h.right a.ends) _ (by omega) (by omega)
  · intro w o h
    obtain ⟨E,le,g⟩ := a.exceptions (h.left b.ends)
    obtain ⟨F,lf,g'⟩ := b.exceptions (h.right a.ends)
    refine ⟨E ∪ F,(Finset.card_union_le E F).trans (Nat.add_le_add le lf),?_⟩
    intro i lo hi mid out
    rw [List.length_append] at hi
    by_cases left : i.val < o+u.length
    · exact g i lo left mid (fun e => out (Finset.mem_union_left _ e))
    · exact g' i (by omega) (by omega) mid (fun e => out (Finset.mem_union_right _ e))

theorem seeds (a : WordCost L w m) :
    pieceSeeds w k M = ∅ ∧ (programSeeds w L).card ≤ m := by
  classical
  obtain ⟨E,le,g⟩ := a.exceptions (Enclosed.all w)
  refine ⟨Finset.eq_empty_of_forall_notMem (fun i =>
    (a.checks (Enclosed.all w) i (by omega) (by omega)).clean),?_⟩
  apply le_trans _ le
  apply Finset.card_le_card
  intro i h
  obtain ⟨_,mid,bad⟩ := Finset.mem_filter.mp h
  exact Classical.byContradiction (fun e => bad (g i (by omega) (by omega) mid e))

end WordCost

def spacer (n : ℕ) : Word := List.replicate n P

@[simp] theorem spacer_length (n : ℕ) : (spacer n).length = n := List.length_replicate

theorem Prints.spacer_P (h : Prints w o (spacer n)) (lo : o ≤ i.val)
    (hi : i.val < o+n) : w.get i = P := by
  rw [h.read i ⟨i.val-o,by rw [spacer_length]; omega⟩ (by dsimp; omega)]
  rw [List.get_eq_getElem]
  simp [spacer]

theorem spacer_cost (L : Alphabet q k M) (n : ℕ) : WordCost L (spacer n) 0 := by
  constructor
  · intro w o h pos
    rw [spacer_length] at pos ⊢
    exact ⟨fun _ e => h.spacer_P (by omega) (by omega),
      fun _ e => h.spacer_P (by omega) (by omega)⟩
  · intro w o h i lo hi
    rw [spacer_length] at hi
    have p := h.text.spacer_P lo hi
    apply Checked.spacer (by rw [mem_hs,p]; simp)
    apply Finset.eq_empty_of_forall_notMem
    intro j b
    obtain ⟨step,ne⟩ := mem_alt.mp b
    unfold Along at step
    apply ne
    rw [p]
    by_cases l : j.val < o
    · exact (h.before _ (by omega)).symm
    by_cases r : j.val < o+n
    · exact (h.text.spacer_P (by omega) r).symm
    · exact (h.after _ (by rw [spacer_length]; omega)).symm
  · intro w o h
    refine ⟨∅,le_rfl,?_⟩
    intro i lo hi mid
    rw [spacer_length] at hi
    have black := mem_hs.mp mid.1
    rw [h.text.spacer_P lo hi] at black
    contradiction

end FccHP
