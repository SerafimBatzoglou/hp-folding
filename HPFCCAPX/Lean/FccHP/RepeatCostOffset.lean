module

public import FccHP.TorusCostGraph

/-! A lexicographic offset proof via indexed reads in nested flattened lists. Empty lists contribute zero. -/
@[expose] public section
namespace FccHP.RepeatCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Tripartite Graded
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l t : S → ℕ} {T W : ℕ} {R : ℚ}
variable {g t : S → Fin K → ℕ} {H : ∀ s i, Tripartite (Fin (t s i)) (g s i)}

def offset (w : Fin K → ℕ) (i : Fin K) :=
  ∑ j, if j < i then w j else 0

theorem join (f : Fin K → List X) (i : Fin K) (k : ℕ) (x : X)
    (h : (f i)[k]? = some x) :
    (List.ofFn f).flatten[offset (fun j => (f j).length) i + k]? = some x := by
  induction K with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      have q := (List.getElem?_eq_some_iff.mp h).choose
      simpa [offset] using
        (List.getElem?_append_left (l₂ := (List.ofFn (fun j => f j.succ)).flatten) q).trans h
    | succ i =>
      have w : offset (fun j => (f j).length) i.succ = (f 0).length +
          offset (fun j => (f j.succ).length) i := by
        simp [offset,Fin.sum_univ_succ]
      rw [w,Nat.add_assoc,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      exact ih (fun j => f j.succ) i h

end FccHP.RepeatCost
