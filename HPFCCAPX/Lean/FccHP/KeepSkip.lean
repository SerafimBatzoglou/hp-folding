module

public import FccHP.KeepFrame

/-! Count the all-one prefixes to recover the length of the regenerated unary field. -/
@[expose] public section
namespace FccHP.Keep
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

open Scan

def ones (a : Data) (n : ℕ) := ∑ j : Fin n, cell a j.val

def cut (a : Data) :=
  (∑ i : Fin a.length, flag (ones a (i.val+1) = i.val+1)) + 1

theorem first (a : Data) (n j : ℕ) (h : j ≤ n) :
    cell (Format.unaries n ++ a) j = flag (j < n) := by
  have e : (Format.unaries n).length = n+1 := Format.length_nat n
  rw [← Series.cell_unary]
  simp only [cell,List.getElem?_append_left (by omega : j < (Format.unaries n).length)]

theorem allOnes (a : Data) (n i : ℕ) :
    ones (Format.unaries n ++ a) (i+1) = i+1 ↔ i < n := by
  have size : (∑ _ : Fin (i+1), (1 : ℕ)) = i+1 := by simp
  unfold ones
  by_cases h : i < n
  · refine iff_of_true (Eq.trans ?_ size) h
    apply Finset.sum_congr rfl
    intro j _
    rw [first _ _ _ (by omega)]
    exact ite_eq_left (by omega)
  have e : (∑ j : Fin (i+1), cell (Format.unaries n ++ a) j.val) < i+1 := by
    refine lt_of_lt_of_eq ?_ size
    apply Finset.sum_lt_sum
    · intro j _
      unfold cell
      cases ((Format.unaries n ++ a)[j.val]?).getD false <;> decide
    refine ⟨⟨n,by omega⟩,Finset.mem_univ _,?_⟩
    rw [first _ _ _ le_rfl]
    simp [flag]
  exact iff_of_false (ne_of_lt e) h

theorem cut_eq (a : Data) (n : ℕ) : cut (Format.unaries n ++ a) = n+1 := by
  have e : (Format.unaries n).length = n+1 := Format.length_nat n
  unfold cut
  congr 1
  refine Eq.trans ?_ (Stream.count _ _ (by rw [List.length_append,e]; omega :
    n ≤ (Format.unaries n ++ a).length))
  exact Finset.sum_congr rfl fun _ _ => if_congr (allOnes _ _ _) rfl rfl
end FccHP.Keep
