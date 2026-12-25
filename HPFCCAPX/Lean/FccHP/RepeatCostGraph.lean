module

public import FccHP.RepeatCostRead

/-! Compile the repeated graph on all levels with its population, edge count and the actual six endpoint columns. -/
@[expose] public section
namespace FccHP.RepeatCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Tripartite Graded
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {g t : S → Fin K → ℕ} {H : ∀ s i, Tripartite (Fin (t s i)) (g s i)}

open TorusCost (Plan)

theorem pull {G : ∀ s, Tripartite (Fin (n s)) (m s)}
    (p : Plan src G) {r : X → Data} (g : X → S)
    (u : Output r (fun x => src (g x))) : Plan r (fun x => G (g x)) := by
  refine ⟨reindex p.names g u,reindex p.count g u,?_⟩
  intro d b
  obtain ⟨h,q⟩ := Batch.setup r (fun x => m (g x))
  exact (p.endpt d b).atRow (fun x : Batch.Items (fun y => m (g y)) => g x.1)
    (GateTape.post u _ h) (fun x => x.2) q

theorem compile (r : ℕ) (p : ∀ i, Plan src (fun s => H s i)) :
    Plan src (fun s => repeated r (H s)) := by
  have a : Array src g := fun i => (p i).count
  have w : Array src t := fun i => (p i).names
  refine ⟨populationCost r a w,totalCost r a,?_⟩
  intro d b
  let n := fun s => total r (g s)
  obtain ⟨v,q⟩ := Batch.setup src n
  exact entry (H := fun x : Batch.Items n => H x.1) r
    (fun i => pull (p i) _ v) d b (fun x => x.2) q

def graph (R : ℚ) (K L r : ℕ) (p : Input) :=
  repeated r (TorusCost.graphs (ClauseCost.tests R K L p))

theorem fromInput {p : S → Input} (a : Output src (fun s => (p s).pack))
    (h : 1 < R) (K r : ℕ) {L : ℕ} (pos : 0 < L) :
    Plan src (fun s => graph R K L r (p s)) :=
  compile r (H := fun s => TorusCost.graphs (ClauseCost.tests R K L (p s)))
    (fun i => TorusCost.fromInput (p := p) a (j := fun _ => i) (constant src i.val) h pos)

end FccHP.RepeatCost
