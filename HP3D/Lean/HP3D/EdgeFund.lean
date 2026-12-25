module

public import HP3D.BaseLedger

/-! A reusable account of all remaining ordered contacts. Each
deleted pair has its own capacity. The only deductions are
precisely the unavailable second-edge refunds. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide
namespace Fund
variable (D W : Finset Ix)

def original (i j : Ix) : ℝ := if Adj (old i) (old j) then 1 else 0
def relocated (i j : Ix) : ℝ :=
  if i ∈ W ∧ j ∈ W ∧ Adj (moved i) (moved j) then 1 else 0
def spent (i j : Ix) : ℝ := if i ∈ W ∧ upper i = old j then 1 else 0
def capacity (i j : Ix) := original i j + relocated W i j - spent W i j - spent W j i
def total := ∑ i ∈ D, ∑ j ∈ D, capacity W i j

theorem sum_original : (∑ i ∈ D, ∑ j ∈ D, original i j) = (volume (D.image old):ℝ) := by
  change _ = (links _ _:ℝ)
  simp only [links_sum,sum_image old_inj.injOn,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
    Nat.cast_one,original]

theorem sum_relocated (e : W ⊆ D) :
    (∑ i ∈ D, ∑ j ∈ D, relocated W i j) = (volume (W.image moved):ℝ) := by
  change _ = (links _ _:ℝ)
  simp only [links_sum,sum_image moved_inj.injOn,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
    Nat.cast_one]
  have g : D.filter (· ∈ W) = W := by ext; simp; exact fun h => e h
  have h : (∑ i ∈ D, ∑ j ∈ D, relocated W i j) =
      ∑ i ∈ D.filter (· ∈ W), ∑ j ∈ D.filter (· ∈ W),
        if Adj (moved i) (moved j) then (1:ℝ) else 0 := by
    simp only [relocated,sum_filter,ite_and]
    apply sum_congr rfl
    intro i _
    by_cases b : i ∈ W <;> simp [b]
  rwa [g] at h

theorem sum_spent (e : W ⊆ D) :
    (∑ i ∈ D, ∑ j ∈ D, spent W i j) =
      ((W.filter fun i => upper i ∈ D.image old).card:ℝ) := by
  rw [← sum_subset e (f:=fun i => ∑ j ∈ D, spent W i j)
    (by intro i _ h; simp [spent,h])]
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply sum_congr rfl
  intro i b
  simp only [spent,b,true_and]
  by_cases h : upper i ∈ D.image old
  · obtain ⟨j,t,f⟩ := mem_image.mp h
    rw [ite_eq_left h,← f]
    simp [old_inj.eq_iff,t]
  rw [ite_eq_right h]
  exact sum_eq_zero fun j t => ite_eq_right fun k => h (mem_image.mpr ⟨_,t,k.symm⟩)

theorem identity (e : W ⊆ D) :
    total D W = volume (D.image old) + (volume (W.image moved):ℝ) -
      2*(W.filter fun i => upper i ∈ D.image old).card := by
  have f : (∑ i ∈ D, ∑ j ∈ D, spent W j i) = (∑ i ∈ D, ∑ j ∈ D, spent W i j) :=
    sum_comm
  simp only [total,capacity,sum_sub_distrib,sum_add_distrib,sum_original,sum_relocated D W e,
    f,sum_spent D W e]
  ring

theorem symmetric (i j : Ix) : capacity W i j = capacity W j i := by
  have s : original i j = original j i :=
    if_congr ⟨adj_symm,adj_symm⟩ rfl rfl
  have v : relocated W i j = relocated W j i := by
    unfold relocated
    refine if_congr ?_ rfl rfl
    exact ⟨fun ⟨a,b,d⟩ => ⟨b,a,adj_symm d⟩,fun ⟨a,b,d⟩ => ⟨b,a,adj_symm d⟩⟩
  rw [capacity,capacity,s,v]; ring

theorem nonneg (i j : Ix) : 0 ≤ capacity W i j := by
  have w : 0 ≤ relocated W i j := by unfold relocated; split <;> norm_num
  unfold capacity spent
  by_cases a : i ∈ W ∧ upper i = old j
  · have b : ¬(j ∈ W ∧ upper j = old i) := fun z => no_reverse i j z.2.symm a.2
    have c : Adj (old i) (old j) := a.2 ▸ refund i
    simp [original,a,b,c]; linarith
  by_cases b : j ∈ W ∧ upper j = old i
  · have c : Adj (old i) (old j) := adj_symm (b.2 ▸ refund j)
    rw [ite_eq_right a,ite_eq_left b,original,ite_eq_left c]; linarith
  rw [ite_eq_right a,ite_eq_right b,original]
  split <;> linarith

end Fund
end
end HP3D.Lower.Patch
