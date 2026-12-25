module

public import SquareFold.BlockWitness

/-! Regroup a circular interval of a single parity. A boundary can
cut at most one of the old pairs. Recomputing the greedy pairs cannot
lose any additional double. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP

def EvenSpace (s : Finset ℤ) : Prop := ∀ x ∈ s, ∀ y ∈ s, x%2 = y%2

theorem evenSpace_X {w : Word} {s : Finset (Idx w)} {b : Bool}
    (h : s ⊆ side w b) (rev : Bool) : EvenSpace (X rev s) := by
  intro x hx y hy
  obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,n,rfl⟩ := Finset.mem_image.mp hy
  have e := (mem_side.mp (h m)).2.trans (mem_side.mp (h n)).2.symm
  have eq : i.val % 2 = j.val % 2 := by
    by_cases a : i.val % 2 = 0 <;> by_cases c : j.val % 2 = 0 <;>
      simp [evenIdx,a,c] at e <;> omega
  cases rev <;> simp [coord] <;> omega

def intact (s t : Finset ℤ) := (pairs s).filter fun x => x ∈ t ∧ x+2 ∈ t

theorem intact_bound (s t : Finset ℤ) : (intact s t).card ≤ (pairs t).card := by
  apply Finset.card_le_card_of_injOn (fun x => if x ∈ pairs t then x else x+2)
  · intro x i
    obtain ⟨_,a,b⟩ := Finset.mem_filter.mp i
    change (if x ∈ pairs t then x else x+2) ∈ pairs t
    split
    · assumption
    rename_i no
    exact by_contra fun e => no ((criterion _ _).mpr ⟨a,b,e⟩)
  intro x hx y hy e
  have := separate (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
  dsimp only at e
  split_ifs at e <;> omega

def crossing (s : Finset ℤ) (u : ℤ) := (pairs s).filter fun x => x ≤ u ∧ u < x+2

theorem crossing_bound {s : Finset ℤ} (h : EvenSpace s) (u : ℤ) :
    (crossing s u).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨p,l,r⟩ := Finset.mem_filter.mp hx
  obtain ⟨q,a,b⟩ := Finset.mem_filter.mp hy
  have := h _ (start p) _ (start q)
  omega

theorem clip_singles {s t : Finset ℤ} (h : EvenSpace s) (sub : t ⊆ s) (u v : ℤ)
    (cut : ∀ x ∈ pairs s, ¬ (x ≤ u ∧ u < x+2) → ¬ (x ≤ v ∧ v < x+2) →
      (x ∈ t ↔ x+2 ∈ t)) :
    2*(count t:ℤ)-t.card ≤ 2*(count s:ℤ)-s.card+2 := by
  let bad := pairs s \ intact s t
  let ends := bad.image fun x => x+2
  have subp : bad ⊆ pairs s := Finset.sdiff_subset
  have end_card : ends.card = bad.card := Finset.card_image_of_injective _ (by
    intro a b e
    change a+2=b+2 at e
    omega)
  have dis : Disjoint bad ends := by
    rw [Finset.disjoint_left]
    intro x i j
    obtain ⟨y,p,rfl⟩ := Finset.mem_image.mp j
    exact apart (subp p) (subp i)
  have incl : bad ∪ ends ⊆ s := by
    intro x m
    rcases Finset.mem_union.mp m with i|j
    · exact start (subp i)
    obtain ⟨y,p,rfl⟩ := Finset.mem_image.mp j
    exact finish (subp p)
  have lost : ((bad ∪ ends) ∩ t).card ≤ (crossing s u ∪ crossing s v).card := by
    have data (x : ℤ) (m : x ∈ (bad ∪ ends) ∩ t) :
        rep s x ∈ bad ∧ (x = rep s x ∨ x = rep s x+2) ∧ x ∈ t := by
      obtain ⟨a,b⟩ := Finset.mem_inter.mp m
      rcases Finset.mem_union.mp a with i|j
      · rw [(rep_eq (pair_head (subp i))).mpr (Or.inl rfl)]
        exact ⟨i,Or.inl rfl,b⟩
      obtain ⟨y,p,rfl⟩ := Finset.mem_image.mp j
      rw [(rep_eq (pair_head (subp p))).mpr (Or.inr ⟨subp p,rfl⟩)]
      exact ⟨p,Or.inr rfl,b⟩
    apply Finset.card_le_card_of_injOn (rep s)
    · intro x m
      obtain ⟨p,e,b⟩ := data x m
      have a := subp p
      change rep s x ∈ crossing s u ∪ crossing s v
      simp only [crossing,Finset.mem_union,Finset.mem_filter,a,true_and]
      by_contra n
      have eq := cut _ a (by tauto) (by tauto)
      apply (Finset.mem_sdiff.mp p).2
      apply Finset.mem_filter.mpr
      refine ⟨a,?_⟩
      rcases e with l|l <;> rw [l] at b <;> tauto
    intro x m y n e
    obtain ⟨p,l,i⟩ := data x m
    obtain ⟨_,r,j⟩ := data y n
    by_contra neq
    apply (Finset.mem_sdiff.mp p).2
    refine Finset.mem_filter.mpr ⟨subp p,?_,?_⟩
    · rcases (show rep s x = x ∨ rep s x = y by omega) with a|a <;> rwa [a]
    rcases (show rep s x+2 = x ∨ rep s x+2 = y by omega) with a|a <;> rwa [a]
  have := Finset.card_union_of_disjoint dis
  have := Finset.card_union_add_card_inter (bad ∪ ends) t
  have := Finset.card_le_card (Finset.union_subset incl sub)
  have := Finset.card_union_le (crossing s u) (crossing s v)
  have := crossing_bound h u
  have := crossing_bound h v
  have := intact_bound s t
  have eq : bad.card + (intact s t).card = (pairs s).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have := pair_count s
  have := pair_count t
  omega

end SquareFold.Units
