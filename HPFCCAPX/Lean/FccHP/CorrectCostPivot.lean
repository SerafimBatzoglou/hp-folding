module

public import FccHP.CorrectCostSerialization

/-! Characterize the first nonzero entry by testing the requested coefficient and all earlier positions in the given numbering. -/
@[expose] public section
namespace FccHP.CorrectCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Protect ProbeCost
open Physical (Rows Holds holds every le)
variable {S X : Type} {src a b : S → Data} {i j k t n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Protect.Linear (Row)
variable {I : S → Type} {idx : ∀ s, Fin (n s) ≃ I s}
  {L : ∀ s, List (Row (F (t s)) (I s))} {A B : ∀ s, Row (F (t s)) (I s)}
  {x : ∀ s, I s → F (t s)}

open Linear (pivot)

theorem pivot_iff {J : Type} (e : Fin N ≃ J) (a : Row (F K) J) (j : Fin N) :
    pivot e a = some (e j) ↔ a.coeff (e j) ≠ 0 ∧
      ∀ i : Fin N, i.val < j.val → a.coeff (e i) = 0 := by
  rw [pivot,List.find?_eq_some_iff_getElem]
  simp only [List.length_ofFn,List.getElem_ofFn,decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not,not_not,Equiv.apply_eq_iff_eq]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨i,h,rfl,w⟩ k v
    exact w k.val v
  intro p
  exact ⟨j.val,j.isLt,rfl,fun i h => p ⟨i,h.trans j.isLt⟩ h⟩

theorem Line.pivot (p : Line src idx A) (a : Value src n)
    (j : ∀ s, Fin (n s)) (v : Value src (fun s => (j s).val)) :
    Holds src (fun s => Linear.pivot (idx s) (A s) = some (idx s (j s))) := by
  have b := (p.data.get id (input src) j v).eq (zero _ _)
  let H := fun s (i : Fin (n s)) => i.val < (j s).val → (A s).coeff (idx s i) = 0
  have k : Rows src H := by
    constructor
    intro X r g u i w
    exact (holds (w.lt (reindex v g u))).implies ((p.data.get g u i w).eq (zero _ _))
  exact (b.not.and (k.all a)).iff fun _ => (pivot_iff _ _ _).symm
end FccHP.CorrectCost
