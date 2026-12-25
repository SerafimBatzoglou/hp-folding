module
public import TriAPX.TestDue

/-! Number a finite type by an injective natural key. Both directions
are explicit finite computations, including when the type is empty. -/
@[expose] public section
namespace TriAPX.FiniteRank
open Finset
variable {α : Type} [Fintype α] (key : α → ℕ)

def earlier (a : α) := univ.filter fun b => key b < key a

theorem room (a : α) : (earlier key a).card < Fintype.card α := by
  rw [←card_univ]
  exact card_lt_card ((ssubset_iff_of_subset (filter_subset ..)).mpr
    ⟨a,mem_univ _,by simp⟩)

def rank (a : α) : Fin (Fintype.card α) := ⟨_,room key a⟩

theorem lt {a b : α} (h : key a < key b) : rank key a < rank key b := by
  have u : earlier key a ⊆ earlier key b :=
    fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.trans h⟩
  exact Fin.lt_def.mpr (card_lt_card ((ssubset_iff_of_subset u).mpr
    ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩,by simp [earlier]⟩))

theorem monotone {a b : α} (h : rank key a < rank key b) : key a < key b := by
  by_contra! g
  have u : earlier key b ⊆ earlier key a :=
    fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.trans_le g⟩
  exact (not_le.mpr (Fin.lt_def.mp h)) (card_le_card u)

theorem unique (inj : Function.Injective key) : Function.Injective (rank key) := by
  intro a b h
  rcases lt_trichotomy (key a) (key b) with l|e|r
  · exact ((lt key l).ne h).elim
  · exact inj e
  exact ((lt key r).ne h.symm).elim

variable {n : ℕ} (f : α → Fin n) (inj : Function.Injective f) (size : Fintype.card α = n)
include inj size in
theorem one (i : Fin n) : ∃! a, a ∈ univ ∧ f a = i := by
  have b := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by rw [Fintype.card_fin,size]⟩
  obtain ⟨a,ha⟩ := b.surjective i
  exact ⟨a,⟨mem_univ _,ha⟩,fun y h => inj (h.2.trans ha.symm)⟩

def number : α ≃ Fin n where
  toFun := f
  invFun i := choose (fun a => f a = i) univ (one f inj size i)
  left_inv a := inj (choose_spec (fun b => f b = f a) univ (one f inj size (f a))).2
  right_inv i := (choose_spec (fun a => f a = i) univ (one f inj size i)).2

def enumeration (distinct : Function.Injective key) :=
  number (rank key) (unique key distinct) rfl

end TriAPX.FiniteRank
