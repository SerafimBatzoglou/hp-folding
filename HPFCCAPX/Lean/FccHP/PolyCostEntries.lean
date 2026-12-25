module

public import FccHP.PolyCostBuild

/-! Pointwise identities for the actual little-endian list operations, including trailing zero padding and truncation. -/
@[expose] public section
namespace FccHP.PolyCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Tower
open FieldTable (Ops idOf Element)
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {L : ∀ s, Level (k s)}
variable {x y : ∀ s, (L s).F} {u v : ∀ s, List (L s).F}

variable {E : Type} [Field E]

theorem sumLength (a b : List E) : (Tape.sum a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [Tape.sum]
  | cons x a ih =>
    cases b with
    | nil => simp [Tape.sum]
    | cons y b =>
      simp only [Tape.sum,List.length_cons,ih]
      omega

theorem sumAt (a b : List E) (j : ℕ) :
    coeff (Tape.sum a b) j = coeff a j + coeff b j := by
  simp only [coeff,← Tape.coeff,Tape.poly_sum,Polynomial.coeff_add]

theorem scaled (x : E) (a : List E) (j : ℕ) :
    coeff (Tape.scale x a) j = x * coeff a j := by
  simp only [coeff,← Tape.coeff,Tape.poly_scale,Polynomial.coeff_C_mul]

theorem taken (a : List E) (n : ℕ) (j : Fin (a.take n).length) :
    coeff (a.take n) j.val = coeff a j.val := by
  have h : j.val < min n a.length := by simpa only [List.length_take] using j.isLt
  simp only [coeff,List.getElem?_eq_getElem j.isLt,List.getElem?_eq_getElem (lt_min_iff.mp h).2,
    List.getElem_take]

theorem minCost (u : Value src i) (v : Value src j) :
    Value src (fun s => min (i s) (j s)) :=
  ((u.lt v).choose u v).congr fun _ => by rw [min_def]; split_ifs <;> omega

theorem maxCost (u : Value src i) (v : Value src j) :
    Value src (fun s => max (i s) (j s)) :=
  ((u.lt v).choose v u).congr fun _ => by rw [max_def]; split_ifs <;> omega

end FccHP.PolyCost
