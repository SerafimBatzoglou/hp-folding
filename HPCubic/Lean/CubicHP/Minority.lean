module

public import CubicHP.Optimum
public import CubicHP.Parity

/-! Count contacts from either index parity, reserving both backbone neighbors
at interior sites. The two free ends cost at most one contact each. -/
@[expose] public section
namespace CubicHP

def color (w : Word) (p : ℕ) := (hs w).filter fun i => i.val % 2 = p
def minority (w : Word) := min (color w 0).card (color w 1).card

namespace Fold
variable {w : Word} (f : Fold w)

/-- Orient every contact out of the chosen color. -/
theorem counted_from (p : ℕ) (hp : p < 2) :
    ∑ i ∈ color w p, (f.mates i).card = f.score := by
  let charge (i j : Idx w) : ℕ :=
    if i.val % 2 = p ∧ ¬ Along i j ∧ Adj (f.pos i) (f.pos j) then 1 else 0
  have row (i : Idx w) : (∑ j ∈ hs w, charge i j) =
      if i.val % 2 = p then (f.mates i).card else 0 := by
    by_cases h : i.val % 2 = p
    · simp [charge,h,mates,← Finset.sum_filter]
    · simp [charge,h]
  have pair (i j : Idx w) :
      charge i j + charge j i =
        if ¬ Along i j ∧ Adj (f.pos i) (f.pos j) then 1 else 0 := by
    have s : Adj (f.pos j) (f.pos i) ↔ Adj (f.pos i) (f.pos j) :=
      ⟨adj_symm,adj_symm⟩
    have u : Along j i ↔ Along i j := ⟨along_symm,along_symm⟩
    by_cases a : Adj (f.pos i) (f.pos j)
    · have := f.adj_parity a
      simp only [charge,s,u,a,and_true]
      split_ifs <;> omega
    · simp [charge,s,a]
  have total : (∑ i ∈ hs w, ∑ j ∈ hs w, (charge i j + charge j i)) = 2*f.score := by
    simp_rw [pair]
    rw [← f.sum_mates]
    apply Finset.sum_congr rfl
    intro i _
    simp [mates,← Finset.sum_filter]
  simp_rw [Finset.sum_add_distrib] at total
  rw [Finset.sum_comm (f := fun i j => charge j i)] at total
  simp_rw [row] at total
  rw [color,Finset.sum_filter]
  omega

def backbone (i : Idx w) := Finset.univ.filter fun j : Idx w => Along i j

theorem degree (i : Idx w) :
    (f.mates i).card + (backbone i).card ≤ 6 := by
  have dis : Disjoint (f.mates i) (backbone i) := by
    refine Finset.disjoint_left.mpr fun j hm hb => ?_
    exact (f.mem_mates.mp hm).2.1 (Finset.mem_filter.mp hb).2
  have sub : ((f.mates i ∪ backbone i).image f.pos) ⊆ star (f.pos i) := by
    intro y hy
    obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp hy
    apply mem_star.mpr
    rcases Finset.mem_union.mp h with a|a
    · exact (f.mem_mates.mp a).2.2
    · exact f.adj_of_along (Finset.mem_filter.mp a).2
  have u := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ f.unique,Finset.card_union_of_disjoint dis,
       card_star] at u

theorem degree_ends (i : Idx w) :
    (f.mates i).card ≤ 4 + (if i.val = 0 then 1 else 0) +
      (if i.val+1 = w.length then 1 else 0) := by
  have d := f.degree i
  have prev (h : 0 < i.val) :
      (⟨i.val-1, by omega⟩ : Idx w) ∈ backbone i := by
    simp only [backbone,Finset.mem_filter,Finset.mem_univ,true_and,Along]
    omega
  have next (h : i.val+1 < w.length) :
      (⟨i.val+1,h⟩ : Idx w) ∈ backbone i := by
    simp [backbone,Along]
  by_cases hl : 0 < i.val
  · by_cases hr : i.val+1 < w.length
    · have two : 1 < (backbone i).card :=
        Finset.one_lt_card.mpr ⟨_,prev hl,_,next hr,fun eq => by
          have := congrArg Fin.val eq
          dsimp at this
          omega⟩
      omega
    · have := Finset.card_pos.mpr ⟨_,prev hl⟩
      split_ifs <;> omega
  · by_cases hr : i.val+1 < w.length
    · have := Finset.card_pos.mpr ⟨_,next hr⟩
      split_ifs <;> omega
    · split_ifs <;> omega

theorem color_bound (p : ℕ) (hp : p < 2) : f.score ≤ 4*(color w p).card + 2 := by
  have unique (r : Idx w → Prop) [DecidablePred r]
      (single : ∀ i j, r i → r j → i = j) :
      (∑ i ∈ color w p, if r i then 1 else 0 : ℕ) ≤ 1 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one]
    exact Finset.card_le_one.mpr fun i hi j hj =>
      single i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have left := unique (fun i => i.val = 0) fun i j a b => Fin.ext (a.trans b.symm)
  have right := unique (fun i => i.val + 1 = w.length) fun i j a b => Fin.ext (by omega)
  have bound := Finset.sum_le_sum (s := color w p) fun i _ => f.degree_ends i
  rw [f.counted_from p hp,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm _ 4] at bound
  omega

theorem minority_bound : f.score ≤ 4*minority w + 2 := by
  have := f.color_bound 0 (by decide)
  have := f.color_bound 1 (by decide)
  unfold minority
  omega

theorem zero_minority (h : minority w = 0) : f.score = 0 := by
  have z (p : ℕ) (hp : p < 2) (c : (color w p).card = 0) : f.score = 0 := by
    rw [← f.counted_from p hp,Finset.card_eq_zero.mp c,Finset.sum_empty]
  unfold minority at h
  rcases show (color w 0).card = 0 ∨ (color w 1).card = 0 by omega with h|h
  · exact z 0 (by decide) h
  · exact z 1 (by decide) h

end Fold

theorem optimum_bound (w : Word) : optimum w ≤ 4*minority w + 2 :=
  (best_exists w).choose.minority_bound

end CubicHP
