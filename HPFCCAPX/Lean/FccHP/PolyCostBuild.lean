module

public import FccHP.PolyCostAccess

/-! Construct a whole list from its computed length and a uniform producer of in-range entries. -/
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

theorem serialize (L : Level K) (a : List L.F) :
    Series.join (fun j : Fin a.length => unaries (idOf L (a.get j))) = body L a := by
  simp only [Series.join,body,List.flatMap_def]
  simpa only [List.ofFn_get,Function.comp_def] using
    congrArg List.flatten (List.map_ofFn (f := a.get) (g := fun x => unaries (idOf L x))).symm

theorem build (a : Value src (fun s => (u s).length))
    (h : ∀ {X : Type} {z : X → Data} (g : X → S), Output z (fun t => src (g t)) →
      ∀ j : ∀ t, Fin (u (g t)).length, Value z (fun t => (j t).val) →
      Element z (fun t => L (g t)) (fun t => coeff (u (g t)) (j t).val)) :
    Vec src L u := by
  refine a.word.append ?_
  refine (WordPrint.each a (fun s j => unaries (idOf (L s) ((u s).get j))) ?_).congr
    fun s => serialize _ _
  intro X z g w j v
  have p := h g w j v
  simpa only [Element,Value,coeff,List.getElem?_eq_getElem (j _).isLt,Option.getD_some,List.get_eq_getElem]
    using p

theorem Vec.congr (p : Vec src L u) (h : ∀ s, u s = v s) : Vec src L v :=
  (funext h) ▸ p

theorem eq (a : Element src L x) (e : ∀ s, x s = y s) : Element src L y :=
  (funext e) ▸ a

end FccHP.PolyCost
