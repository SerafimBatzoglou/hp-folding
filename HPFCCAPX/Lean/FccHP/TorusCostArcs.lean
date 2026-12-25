module

public import FccHP.TorusCostLabels

/-! The endpoint and color tables of internal faces and the six shared arcs per element are fixed independently of the instance. -/
@[expose] public section
namespace FccHP.TorusCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Torus
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l t : S → ℕ} {T W : ℕ} {R : ℚ}
variable {G : ∀ s, Iterate.System (n s)} {Z : ∀ s, Scheme (n s) (m s)}

def side (b : Bool) (e : Arc N M) := if b then e.2 else e.1

def key (b : Bool) (e : Arc N M) := (vid N M (side b e)).val

theorem inner (p : TripleCost.Plan src Z) (i : ∀ s, Fin (m s))
    (a : Value src (fun s => (i s).val)) (x : Point) (d : Side) (b : Bool) :
    Value src (fun s => key b (inside (Z s) (i s) x d)) := by
  have h := tagCost p i a
  by_cases v : tone (east x) = d
  · cases b <;> simp only [key,side,inside,color,show ∀ s y, (tag (Z s) (i s) y).1 = y from
      fun _ _ => rfl,v,ite_true,Bool.false_eq_true,ite_false] <;> exact h _
  by_cases w : tone (north x) = d
  · cases b <;> simp only [key,side,inside,color,show ∀ s y, (tag (Z s) (i s) y).1 = y from
      fun _ _ => rfl,v,w,ite_true,Bool.false_eq_true,ite_false] <;> exact h _
  cases b <;> simp only [key,side,inside,color,show ∀ s y, (tag (Z s) (i s) y).1 = y from
      fun _ _ => rfl,ite_eq_right v,ite_eq_right w,ite_true,Bool.false_eq_true,ite_false] <;> exact h _

theorem rim (p : Value src n) (q : Value src m) (i : ∀ s, Fin (n s))
    (a : Value src (fun s => (i s).val)) (r d : Side) (f b : Bool) :
    Value src (fun s => key b (outside (m s) r (i s) f d)) := by
  cases b <;> exact sharedName p q (i := i) a _

end FccHP.TorusCost
