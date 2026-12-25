module

public import FccHP.PolyCostLists

/-! Run a bounded fold from the high coefficient down. The invariant is the full output tape of the recurrence on the suffix already read. -/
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

def tail {E : Type} (a : List E) (k : ℕ) := a.drop (a.length-k)

def index {E : Type} {a : List E} (j : Fin a.length) : Fin a.length :=
  ⟨a.length-(j.val+1),by have := j.isLt; omega⟩

theorem step {E : Type} (a : List E) (j : Fin a.length) :
    tail a (j.val+1) = a.get (index j) :: tail a j.val := by
  change a.drop (index j).val = _
  rw [tail,List.drop_eq_getElem_cons (index j).isLt]
  have : (index j).val+1 = a.length-j.val := by
    have := j.isLt
    simp only [index]
    omega
  rw [this]
  rfl

theorem fold (a : Vec src L u) (q : Value src m) (f : ∀ s, List (L s).F → Data)
    (start : Output src (fun s => f s []))
    (cap : ∀ s t, t.length ≤ (u s).length → (f s t).length ≤ m s)
    (next : ∀ {X : Type} {z : X → Data} (g : X → S), Output z (fun t => src (g t)) →
      ∀ x : ∀ t, (L (g t)).F, Element z (fun t => L (g t)) x →
      ∀ y : ∀ t, List (L (g t)).F, Output z (fun t => f (g t) (y t)) →
        Output z (fun t => f (g t) (x t :: y t))) :
    Output src (fun s => f s (u s)) := by
  refine Output.congr (Stages.run a.parts.1 q (fun s j => f s (tail (u s) j))
    (start.congr fun _ => by simp [tail]) (fun s _ _ => cap s _ (by simp [tail])) ?_)
    (fun _ => by simp [tail])
  intro X z g w j e b
  have h := a.pull g w
  have x := h.get (fun t => index (j t)) (h.parts.1.sub (e.add (constant z 1)))
  exact (next g w _ x (fun t => tail (u (g t)) (j t).val) b).congr
    fun _ => by rw [step]

end FccHP.PolyCost
