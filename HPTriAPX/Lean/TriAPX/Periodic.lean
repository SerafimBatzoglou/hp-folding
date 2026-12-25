module
public import TriAPX.Pages

/-! A one-page periodic matching uses at least p positions per edge
on average. The endpoints of the first edge have the same residue,
so rounding the bound on its interior pays for the edge itself. -/
@[expose] public section
namespace TriAPX
open Finset
variable {α : Type} {S T : Finset α} {L R : α → ℕ} {p : ℕ}

structure Nested (S : Finset α) (L R : α → ℕ) (p : ℕ) : Prop where
  ordered : ∀ a ∈ S, L a < R a
  multiple : ∀ a ∈ S, ∃ k : ℕ, R a = L a + k*p
  compare : ∀ a ∈ S, ∀ b ∈ S, b ≠ a → L a ≤ L b →
    L a < L b ∧ (R b < R a ∨ R a < L b)

namespace Nested

theorem restrict (h : Nested S L R p) (s : T ⊆ S) : Nested T L R p where
  ordered a ha := h.ordered a (s ha)
  multiple a ha := h.multiple a (s ha)
  compare a ha b hb := h.compare a (s ha) b (s hb)

theorem count [DecidableEq α] {S : Finset α} (h : Nested S L R p) {lo hi : ℕ}
    (range : ∀ a ∈ S, lo ≤ L a ∧ R a < hi) : S.card*p ≤ hi-lo := by
  by_cases n : S.Nonempty
  · obtain ⟨a,ha,minL⟩ := exists_min_image S L n
    let I := (S.erase a).filter fun b => R b < R a
    let J := (S.erase a).filter fun b => ¬R b < R a
    have size : I.card + J.card + 1 = S.card := by
      rw [←card_erase_add_one ha]
      exact congrArg (· + 1) (card_filter_add_card_filter_not _)
    have si : I ⊆ S.erase a := filter_subset ..
    have sj : J ⊆ S.erase a := filter_subset ..
    have small := card_erase_lt_of_mem ha
    have ri : ∀ b ∈ I, L a + 1 ≤ L b ∧ R b < R a := by
      intro b hb
      obtain ⟨ne,m⟩ := mem_erase.mp (si hb)
      exact ⟨(h.compare a ha b m ne (minL _ m)).1,(mem_filter.mp hb).2⟩
    have rj : ∀ b ∈ J, R a + 1 ≤ L b ∧ R b < hi := by
      intro b hb
      obtain ⟨ne,m⟩ := mem_erase.mp (sj hb)
      exact ⟨(h.compare a ha b m ne (minL _ m)).2.resolve_left (mem_filter.mp hb).2,
        (range b m).2⟩
    have inner := count (h.restrict (si.trans (erase_subset ..))) ri
    have later := count (h.restrict (sj.trans (erase_subset ..))) rj
    obtain ⟨k,hk⟩ := h.multiple a ha
    have := h.ordered a ha
    have := range a ha
    have lt : I.card < k := by
      by_contra bad
      have := Nat.mul_le_mul_right p (le_of_not_gt bad)
      omega
    have u := Nat.mul_le_mul_right p (show I.card+1 ≤ k from lt)
    rw [Nat.succ_mul] at u
    rw [←size,Nat.succ_mul,Nat.add_mul]
    omega
  rw [not_nonempty_iff_eq_empty.mp n,card_empty,zero_mul]
  exact Nat.zero_le _
termination_by S.card
decreasing_by
  · exact lt_of_le_of_lt (card_le_card si) small
  exact lt_of_le_of_lt (card_le_card sj) small

end Nested
end TriAPX
