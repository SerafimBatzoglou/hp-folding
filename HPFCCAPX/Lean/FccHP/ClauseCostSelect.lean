module

public import FccHP.ClauseCostRanks

/-! A scan over all numbered positions uniquely inverts a within-variable rank, even with identical repeated literals. -/
@[expose] public section
namespace FccHP.ClauseCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Clause
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l t : S → ℕ} {T W : ℕ} {R : ℚ}
variable {G : ∀ s, Iterate.System (n s)} {F : ∀ s, Formula (v s) (l s)}

variable (F : Formula M N) (z : Fin M)

def select (k : ℕ) :=
  ∑ j : Fin (N*3), (flag (owner F j = z) * flag (Occurrence.prior (owner F) z j.val = k)) * j.val

theorem chosen (i : Fin (Split.Width F z)) (j : Fin (N*3)) :
    owner F j = z ∧ Occurrence.prior (owner F) z j.val = i.val ↔
      j = Split.var (Split.label F z i) := by
  have e : ∀ x : Occ N, positions N (Split.var x) = x := fun x => (positions N).apply_symm_apply _
  constructor
  · rintro ⟨h,q⟩
    have a := rank F (positions N j) z h
    rw [show Split.var (positions N j) = j from (positions N).symm_apply_apply j,q] at a
    have b := congrArg (Split.number F z) (Fin.ext a)
    rw [Equiv.apply_symm_apply] at b
    exact (positions N).injective ((congrArg Subtype.val b).symm.trans (e _).symm)
  rintro rfl
  refine ⟨by rw [owner,Function.comp_apply,e,Split.label_name],?_⟩
  rw [rank F _ z (Split.label_name _ _ _)]
  exact congrArg Fin.val ((Split.number F z).symm_apply_apply i)

theorem select_eq (i : Fin (Split.Width F z)) :
    select F z i.val = (Split.var (Split.label F z i)).val := by
  rw [select]
  have w (j : Fin (N*3)) : flag (owner F j = z) *
      flag (Occurrence.prior (owner F) z j.val = i.val) = flag (j = Split.var (Split.label F z i)) := by
    simp only [← chosen F z i j]
    by_cases h : owner F j = z <;> simp [flag,h]
  simp only [w]
  simp [flag]

end FccHP.ClauseCost
