module

public import SquareHP.Minority

/-! Section 2. The endpoint-sensitive upper bound, for arbitrary words.
We reuse the unrestricted physical model, not a hardness theorem. -/

@[expose] public section
namespace SquareFold
open SquareHP

variable {w : Word}

/-- The two missing backbone steps are counted separately, even for a singleton. -/
def free (i : Idx w) : ℕ :=
  (if i.val = 0 then 1 else 0) + (if i.val + 1 = w.length then 1 else 0)

def ends (w : Word) (b : Bool) : ℕ := ∑ i ∈ side w b, free i

theorem backbone_size (i : Idx w) : (backbone i).card + free i = 2 := by
  by_cases l : i.val = 0
  · by_cases r : i.val + 1 = w.length
    · have e : backbone i = ∅ := by
        ext j
        simp only [mem_backbone, Along, Finset.notMem_empty, iff_false]
        omega
      rw [free, ite_eq_left l, ite_eq_left r, e, Finset.card_empty]
    · let j : Idx w := ⟨i.val + 1, by omega⟩
      have e : backbone i = {j} := by
        ext k
        simp only [mem_backbone, Along, Finset.mem_singleton, Fin.ext_iff,j]
        omega
      rw [free, ite_eq_left l, ite_eq_right r, e, Finset.card_singleton]
  let j : Idx w := ⟨i.val - 1, by omega⟩
  by_cases r : i.val + 1 = w.length
  · have e : backbone i = {j} := by
      ext k
      simp only [mem_backbone, Along, Finset.mem_singleton, Fin.ext_iff,j]
      omega
    simp [free,l,r,e]
  let k : Idx w := ⟨i.val + 1, by omega⟩
  have ne : j ≠ k := by simp [j,k]
  have e : backbone i = {j,k} := by
    ext t
    simp only [mem_backbone, Along, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,j,k]
    omega
  rw [e,Finset.card_pair ne]
  simp [free,l,r]

theorem degree (f : Fold w) (i : Idx w) : (f.mates i).card ≤ 2 + free i := by
  have dis : Disjoint (backbone i) (f.mates i) :=
    Finset.disjoint_left.mpr fun _ h m => (f.mem_mates.mp m).2.1 (mem_backbone.mp h)
  have bound := Finset.card_le_card (f.local_subset i)
  rw [Fold.localSites, Finset.card_image_of_injective _ f.unique,
    Finset.card_union_of_disjoint dis, card_star] at bound
  have := backbone_size i
  omega

theorem score_bound (f : Fold w) (b : Bool) :
    f.score ≤ 2 * (side w b).card + ends w b := by
  have h := Finset.sum_le_sum (s := side w b) (fun i _ => degree f i)
  rw [f.score_side, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_id, mul_comm] at h
  exact h

theorem ends_bound (w : Word) : ends w true + ends w false ≤ 2 := by
  have h := Finset.sum_union (disjoint_side w true) (f := free)
  rw [split_side] at h
  change _ = ends w true + ends w false at h
  rw [← h]
  simp only [free, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, Nat.cast_id, mul_one]
  have l : ((hs w).filter fun i => i.val = 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact Fin.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have r : ((hs w).filter fun i => i.val + 1 = w.length).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact Fin.ext (Nat.succ.inj ((Finset.mem_filter.mp hi).2.trans
      (Finset.mem_filter.mp hj).2.symm))
  omega

def lo (w : Word) := min (side w true).card (side w false).card
def hi (w : Word) := max (side w true).card (side w false).card

def cap (w : Word) := 2 * lo w + 1 + if lo w < hi w then 1 else 0

/-- A selected cycle may be opened on an H--H edge of the original word. -/
def twoEnds (w : Word) : Prop := 0 < ends w true ∧ 0 < ends w false

instance (w : Word) : Decidable (twoEnds w) := by unfold twoEnds; infer_instance

def special (c : ℕ) : Prop := c = 61 ∨ c = 67

instance (c : ℕ) : Decidable (special c) := by unfold special; infer_instance

def budget (w : Word) :=
  if special (cap w) ∧ ¬twoEnds w then cap w - 1 else cap w

theorem capacity (f : Fold w) : f.score ≤ cap w := by
  have ht := score_bound f true
  have hf := score_bound f false
  have e := ends_bound w
  unfold cap lo hi
  split <;> omega

theorem budget_bound (f : Fold w) : f.score ≤ budget w := by
  unfold budget
  split
  · rename_i h
    have ht := score_bound f true
    have hf := score_bound f false
    unfold special twoEnds cap lo hi at *
    split at * <;> omega
  · exact capacity f

theorem optimum_bound (w : Word) : optimum w ≤ budget w :=
  budget_bound (best_exists w).choose

end SquareFold
