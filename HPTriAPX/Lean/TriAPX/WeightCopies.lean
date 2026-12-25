module
public import TriAPX.LevelWeights

/-! Convert the rational weights into positive copy counts. The
product of all the original sizes is a common integer scale. -/
@[expose] public section
namespace TriAPX.Weights
open Finset
variable (W : Weights) (m : Fin W.t → ℕ)

def copies (i : Fin W.t) := W.weight i * ∏ j ∈ univ.erase i, m j

theorem scalePos (live : ∀ i, 0 < m i) : 0 < ∏ i, m i :=
  Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun i _ => (live i).ne'))

theorem copiesPos (live : ∀ i, 0 < m i) (i : Fin W.t) : 0 < W.copies m i :=
  Nat.mul_pos (W.positive i)
    (Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun j _ => (live j).ne')))

theorem population (i : Fin W.t) : W.copies m i*m i = W.size (∏ j, m j) i := by
  rw [copies,size,mul_assoc,prod_erase_mul _ m (mem_univ i)]

variable {n v : ℕ} (level : Fin n → Fin W.t)

def Balanced (unit : ℕ) :=
  ∀ j, (univ.filter fun i => level i = j).card = W.size unit j

theorem balance {unit : ℕ} (h : W.Balanced level unit) : n = W.total unit := by
  rw [total,←card_fin n,card_eq_sum_card_fiberwise (f := level) (t := univ)
    (fun i _ => mem_univ _)]
  exact sum_congr rfl (fun j _ => h j)

theorem rest {unit : ℕ} (h : W.Balanced level unit) (j : Fin W.t) (F : Formula v n)
    (a : Assignment v) (ok : ∀ i, level i ≤ j → (F i).trueAt a) :
    (failures F a).card ≤ W.after unit j := by
  let S := univ.filter (j < ·)
  have sub : failures F a ⊆ univ.filter fun i => level i ∈ S := by
    intro i r
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,lt_of_not_ge
      (fun e => (mem_filter.mp r).2 (ok i e))⟩⟩
  apply (card_le_card sub).trans
  rw [←sum_card_fiberwise_eq_card_filter]
  exact le_of_eq (sum_congr rfl (fun i _ => h i))

theorem pick {k g u : ℕ} (bad : Fin k → ℕ) (few : g*(∑ i, bad i) < k*u) :
    ∃ i, g*bad i < u := by
  by_contra! h
  have z := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,←mul_sum] at z
  exact few.not_ge z

end TriAPX.Weights
