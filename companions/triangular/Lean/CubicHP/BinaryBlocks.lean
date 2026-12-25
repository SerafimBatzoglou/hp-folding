module

public import CubicHP.Nearest

/-! One binary block per field element. Sum Hamming distances
    over the actual concatenated bit string. -/
@[expose] public section
namespace CubicHP.Witness
open Clause Constraint
variable {k : ℕ} {F : Type} [Fintype F] [DecidableEq F] (label : F ≃ Assignment k)

def offset : F × Fin (2^k) ≃ Fin (2^k * 2^k) :=
  (Equiv.prodCongr (label.trans finFunctionFinEquiv) (Equiv.refl _)).trans finProdFinEquiv

def row (y : Assignment (2^k*2^k)) (i : F) : Assignment (2^k) :=
  fun j => y (offset label (i,j))

def concat (x : F → F) : Assignment (2^k*2^k) := fun i =>
  let p := (offset label).symm i
  book (label (x p.1)) p.2

def symbols (y : Assignment (2^k*2^k)) (i : F) : F :=
  label.symm (nearest (row label y i))

omit [DecidableEq F] in
theorem total (y : Assignment (2^k*2^k)) (x : F → F) :
    distance y (concat label x) = ∑ i, distance (row label y i) (book (label (x i))) := by
  unfold distance
  simp only [Finset.card_filter]
  symm
  let f := fun a : F × Fin (2^k) =>
    if row label y a.1 a.2 ≠ book (label (x a.1)) a.2 then 1 else 0
  refine (Fintype.sum_prod_type f).symm.trans (Fintype.sum_equiv (offset label) f _ ?_)
  intro a
  simp [f,row,concat]

theorem symbol_bound {y : Assignment (2^k*2^k)} {x : F → F}
    (ok : 32*distance y (concat label x) < 2^k*2^k) :
    (Finset.univ.filter fun i => symbols label y i ≠ x i).card ≤ 2^k / 8 := by
  let S := Finset.univ.filter fun i => symbols label y i ≠ x i
  have cost (i : F) (m : i ∈ S) :
      2^k ≤ 4*distance (row label y i) (book (label (x i))) := by
    apply mistake
    intro eq
    exact (Finset.mem_filter.mp m).2 (by rw [symbols,eq,Equiv.symm_apply_apply])
  have b := (Finset.sum_le_sum cost).trans
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  rw [Finset.sum_const,smul_eq_mul,← Finset.mul_sum,← total] at b
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := k) (by decide : 0 < 2))
  change S.card*8*2^k ≤ _
  rw [Nat.mul_comm S.card, Nat.mul_assoc]
  omega

end CubicHP.Witness
