module

public import SquareHP.FreePieces

/-! A token has weight one, a cover weight two. Count missing labels
    only once across both classes. -/
@[expose] public section
namespace SquareHP.Strip

namespace Occupancy
variable {ι : Type} [DecidableEq ι] {F T C A : Finset ι} {home : ι → ι}

def load (T : Finset ι) (home : ι → ι) (i : ι) := (T.filter (fun j => home j = i)).card
def full (F T : Finset ι) (home : ι → ι) := F.filter (fun i => load T home i = 3)

theorem sum_load (h : ∀ j ∈ T, home j ∈ F) :
    ∑ i ∈ F, load T home i = T.card := by
  unfold load
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  have e : T.filter (fun j => home j ∈ F) = T := by
    ext j
    exact Finset.mem_filter.trans ⟨And.left,fun t => ⟨t,h j t⟩⟩
  rw [e]

structure Assigned (F T C : Finset ι) (home : ι → ι) : Prop where
  token : ∀ j ∈ T, home j ∈ F
  cover : ∀ j ∈ C, home j ∈ F
  capacity : ∀ i ∈ F, load T home i ≤ 3
  unique : ∀ i ∈ F, load C home i ≤ 1
  exclusive : ∀ i ∈ F, load C home i = 0 ∨ load T home i = 0

theorem Assigned.weight (G : Assigned F T C home) :
    T.card + 2*C.card ≤ 2*F.card + (full F T home).card := by
  have one (i) (m : i ∈ F) : load T home i + 2*load C home i ≤
      2 + if load T home i = 3 then 1 else 0 := by
    have := G.capacity i m
    have := G.unique i m
    have := G.exclusive i m
    split <;> omega
  have b := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_load G.token,sum_load G.cover,
    Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_comm F.card] at b
  exact b

theorem removed (h : Disjoint T C) (A : Finset ι) :
    T.card + 2*C.card ≤ (T \ A).card + 2*(C \ A).card + 2*A.card := by
  have dis : Disjoint (T ∩ A) (C ∩ A) :=
    h.mono Finset.inter_subset_left Finset.inter_subset_left
  have sub : T ∩ A ∪ C ∩ A ⊆ A :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have b := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at b
  have := Finset.card_sdiff_add_card_inter T A
  have := Finset.card_sdiff_add_card_inter C A
  omega

theorem count {q : ℕ} (sep : Disjoint T C) (tokens : T.card = 3*q)
    (covers : C.card+q = F.card) (G : Assigned F (T \ A) (C \ A) home) :
    q ≤ (full F (T \ A) home).card + 2*A.card := by
  have := G.weight
  have := removed sep A
  omega

theorem loss {q : ℕ} {D B : Finset ι} (sep : Disjoint T C) (tokens : T.card = 3*q)
    (covers : C.card+q = F.card) (G : Assigned F (T \ (D ∪ B)) (C \ (D ∪ B)) home)
    (b : B.card ≤ 169 + 29*D.card) :
    q ≤ (full F (T \ (D ∪ B)) home).card + 338 + 60*D.card := by
  have := count sep tokens covers G
  have := Finset.card_union_le D B
  omega

end Occupancy
end SquareHP.Strip
