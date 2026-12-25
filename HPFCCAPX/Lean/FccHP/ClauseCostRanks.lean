module

public import FccHP.ClauseCostBuild

/-! Match the list order in the formula splitter to the prefix counts on its numbered literals. -/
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

def owner (F : Formula M N) := F.name ∘ positions N

theorem ordered (F : Formula M N) (z : Fin M) :
    Clause.rows F z = (Normalize.copies (owner F) z).map (positions N) := by
  have w : List.ofFn (positions N) = (List.finRange _).map (positions N) := by
    simp [List.finRange,Function.comp_def]
  rw [Clause.rows,w,List.filter_map]
  rfl

theorem width (F : Formula M N) (z : Fin M) :
    Occurrence.prior (owner F) z (N*3) = Split.Width F z := by
  rw [Occurrence.width,Split.Width,ordered,List.length_map]

theorem rank (F : Formula M N) (x : Occ N) (z : Fin M) (h : F.name x = z) :
    Occurrence.prior (owner F) z (Split.var x).val =
      ((Split.number F z).symm ⟨x,h⟩).val := by
  have e : owner F (Split.var x) = z := by simp [owner,Split.var,h]
  rw [Occurrence.position _ _ _ e]
  change (Normalize.copies (owner F) z).idxOf (Split.var x) = (Clause.rows F z).idxOf x
  rw [ordered]
  obtain ⟨i,rfl⟩ := (positions N).surjective x
  simp only [Split.var,Equiv.symm_apply_apply]
  generalize Normalize.copies (owner F) z = t
  induction t with
  | nil => rfl
  | cons a t ih =>
    by_cases k : a = i
    · simp [k]
    simp [k,ih]

end FccHP.ClauseCost
