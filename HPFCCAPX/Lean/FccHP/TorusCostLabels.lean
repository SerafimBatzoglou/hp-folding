module

public import FccHP.TripleCostScheme

/-! Vertex names in the graph gadget combine a fixed point with either a private matching triple or a shared element. -/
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

theorem privateName (p : Value src n) (q : Value src m) {i : ∀ s, Fin (m s)}
    (a : Value src (fun s => (i s).val)) (x : Point) :
    Value src (fun s => (vid (n s) (m s) (x,.inl (i s))).val) :=
  a.add ((q.add p).mul (constant _ (finProdFinEquiv x).val))

theorem sharedName (p : Value src n) (q : Value src m) {i : ∀ s, Fin (n s)}
    (a : Value src (fun s => (i s).val)) (x : Point) :
    Value src (fun s => (vid (n s) (m s) (x,.inr (i s))).val) :=
  (q.add a).add ((q.add p).mul (constant _ (finProdFinEquiv x).val))

theorem tagCost (p : TripleCost.Plan src Z) (i : ∀ s, Fin (m s))
    (a : Value src (fun s => (i s).val)) (x : Point) :
    Value src (fun s => (vid (n s) (m s) (tag (Z s) (i s) x)).val) := by
  by_cases h : Torus.shared x
  · simp only [tag,ite_eq_left h]
    exact sharedName p.elements p.triples (i := fun s => Z s (i s) (part x))
      ((p.column (part x)).atRow id (Program.input _) i a) x
  simp only [tag,ite_eq_right h]
  exact privateName p.elements p.triples (i := i) a x

theorem pull (p : TripleCost.Plan src Z) {r : X → Data} (g : X → S)
    (u : Output r (fun x => src (g x))) : TripleCost.Plan r (fun x => Z (g x)) := by
  refine ⟨reindex p.elements g u,reindex p.triples g u,?_⟩
  intro d
  obtain ⟨h,q⟩ := Batch.setup r (fun x => m (g x))
  exact (p.column d).atRow (fun x : Batch.Items (fun y => m (g y)) => g x.1)
    (GateTape.post u _ h) (fun x => x.2) q

end FccHP.TorusCost
