module
public import TriAPX.Guard
public import Mathlib.Order.Interval.Finset.Nat

/-! Increasing partial matches of a string with itself. The alphabet is
arbitrary. The adjacent-interval hypothesis here is precisely the LCS
consequence of 1/8 synchronization, not a string construction. -/
@[expose] public section
namespace TriAPX
open Finset

abbrev Pairs := Finset (ℕ × ℕ)
structure Alignment {α : Type} (s : ℕ → α) (n : ℕ) (M : Pairs) : Prop where
  size : ∀ e ∈ M, e.1 < n ∧ e.2 < n
  equal : ∀ e ∈ M, s e.1 = s e.2
  strict : ∀ e ∈ M, ∀ d ∈ M, e ≠ d →
    (e.1 < d.1 ∧ e.2 < d.2) ∨ (d.1 < e.1 ∧ d.2 < e.2)

def Sync {α : Type} (s : ℕ → α) (n : ℕ) : Prop :=
  ∀ a b c : ℕ, a < b → b < c → c ≤ n →
  ∀ M : Pairs, Alignment s n M →
    (∀ e ∈ M, a ≤ e.1 ∧ e.1 < b ∧ b ≤ e.2 ∧ e.2 < c) →
    16 * M.card < c-a

def holes (n : ℕ) (M : Pairs) := (range n).filter fun i => (i,i) ∉ M

variable {α : Type} {s : ℕ → α} {n : ℕ} {M S : Pairs} {e d : ℕ × ℕ}

namespace Alignment

theorem sub (h : Alignment s n M) (b : S ⊆ M) : Alignment s n S where
  size a ha := h.size a (b ha)
  equal a ha := h.equal a (b ha)
  strict a ha c hc := h.strict a (b ha) c (b hc)

theorem rev (h : Alignment s n M) : Alignment s n (M.image Prod.swap) where
  size _ he := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact (h.size a ha).symm
  equal _ he := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact (h.equal a ha).symm
  strict _ he _ hd ne := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    exact (h.strict a ha b hb (fun k => ne (congrArg Prod.swap k))).imp And.symm And.symm

theorem nondecreasing (h : Alignment s n M) (he : e ∈ M) (hd : d ∈ M)
    (le : e.1 ≤ d.1) : e.2 ≤ d.2 := by
  by_cases b : e = d
  · rw [b]
  have := h.strict e he d hd b
  omega

theorem gap (h : Alignment s n M) (he : e ∈ M) (lt : e.1 < e.2)
    {i : ℕ} (l : e.1 ≤ i) (r : i ≤ e.2) : i ∈ holes n M := by
  have := h.size _ he
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  intro bad
  have t := h.strict e he (i,i) bad (by simp [Prod.ext_iff]; omega)
  simp only at t
  omega

theorem total (h : Alignment s n M) : M.card ≤ n := by
  have sub : M.image Prod.fst ⊆ range n := by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (h.size _ hd).1
  have inj : Set.InjOn Prod.fst (↑M : Set (ℕ × ℕ)) := by
    intro a ha b hb e
    by_contra ne
    have := h.strict a ha b hb ne
    omega
  simpa only [card_range,card_image_iff.mpr inj] using card_le_card sub

end Alignment

def available (T : Finset ℕ) (a : ℕ) := T.filter fun i => a ≤ i

theorem debit {T : Finset ℕ} {l a b : ℕ} (lo : l ≤ a) (q : a ≤ b)
    (fill : ∀ i : ℕ, a ≤ i → i < b → i ∈ T) :
    b-a + (available T b).card ≤ (available T l).card := by
  have d : Disjoint (Ico a b) (available T b) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (not_le.mpr (mem_Ico.mp hi).2) (mem_filter.mp hj).2
  have sub : Ico a b ∪ available T b ⊆ available T l := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨u,v⟩ := mem_Ico.mp h
      exact mem_filter.mpr ⟨fill i u v,lo.trans u⟩
    obtain ⟨u,v⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨u,by omega⟩
  simpa only [card_union_of_disjoint d,Nat.card_Ico] using card_le_card sub

end TriAPX
