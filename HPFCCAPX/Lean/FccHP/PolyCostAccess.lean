module

public import FccHP.PolyCostData

/-! Read any coefficient. Addresses beyond the list return the identifier of the zero element of the current field. -/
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

theorem read (L : Level K) (a : List L.F) (j : Fin a.length) :
    Access.get (body L a) j.val = idOf L (a.get j) := by
  induction a with
  | nil => exact Fin.elim0 j
  | cons x a ih =>
    rw [body,List.flatMap_cons,← body]
    cases j using Fin.cases with
    | zero => exact Port.head _ _
    | succ j =>
      rw [Fin.val_succ,Port.tail]
      exact ih j

def coeff {A : Type} [Zero A] (a : List A) (j : ℕ) := a[j]?.getD 0

theorem Vec.get (p : Vec src L u) (j : ∀ s, Fin (u s).length)
    (q : Value src (fun s => (j s).val)) :
    Element src L (fun s => (u s).get (j s)) :=
  (GateTape.read p.parts.2 q).congr fun _ => read _ _ _

theorem Vec.atIndex (p : Vec src L u) (a : Ops src L) (q : Value src i) :
    Element src L (fun s => coeff (u s) (i s)) := by
  obtain ⟨t,b⟩ := p.parts
  refine ((q.lt t).choose (GateTape.read b q) a.zero).congr ?_
  intro s
  by_cases h : i s < (u s).length
  · simp only [ite_eq_left h,coeff,List.getElem?_eq_getElem h,Option.getD_some]
    exact read (L s) (u s) ⟨_,h⟩
  simp only [ite_eq_right h,coeff,List.getElem?_eq_none (not_lt.mp h),Option.getD_none]

theorem pull (p : Element src L x) {z : X → Data} (g : X → S)
    (h : Output z (fun t => src (g t))) :
    Element z (fun t => L (g t)) (fun t => x (g t)) := reindex p g h

end FccHP.PolyCost
