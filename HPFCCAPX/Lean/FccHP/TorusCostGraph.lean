module

public import FccHP.TorusCostRows

/-! All six graph columns. The third pair is reversed to convert the cyclic CA arcs to the required AC order. -/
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

def pair (G : Tripartite (Fin N) M) (d : Side) :=
  if d = 0 then G.ab else if d = 1 then G.bc else G.ac

def endpointAt (G : Tripartite (Fin N) M) (d : Side) (b : Bool) (i : Fin M) :=
  if b then (pair G d i).2 else (pair G d i).1

structure Plan (src : S → Data) (H : ∀ s, Tripartite (Fin (n s)) (m s)) : Prop where
  names : Value src n
  count : Value src m
  endpt : ∀ d b, Read src m (fun s i => (endpointAt (H s) d b i).val)

theorem compile (p : TripleCost.Plan src Z) : Plan src (fun s => graph (Z s)) := by
  refine ⟨(constant _ 324).mul (p.triples.add p.elements),
    ((constant _ 315).mul p.triples).add ((constant _ 6).mul p.elements),?_⟩
  intro d b
  fin_cases d
  · cases b
    · exact read p 0 false
    exact read p 0 true
  · cases b
    · exact read p 1 false
    exact read p 1 true
  cases b
  · exact read p 2 true
  exact read p 2 false

def graphs {N : Fin K → ℕ} (B : ∀ i, Iterate.System (N i)) :=
  Torus.graphs (Clause.schemes (ClauseCost.formulas B))

theorem fromInput {p : S → Input} (a : Output src (fun s => (p s).pack))
    {j : S → Fin K} (b : Value src (fun s => (j s).val))
    (h : 1 < R) {L : ℕ} (pos : 0 < L) :
    Plan src (fun s => graphs (ClauseCost.tests R K L (p s)) (j s)) :=
  compile (TripleCost.compile (ClauseCost.fromInput (p := p) a (j := j) b h pos))

end FccHP.TorusCost
