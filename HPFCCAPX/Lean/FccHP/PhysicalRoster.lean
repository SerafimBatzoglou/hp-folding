module

public import FccHP.PhysicalAddress

/-! The actual endpoint code oracle specializes to the three families of packet data. -/
@[expose] public section
namespace FccHP.Physical
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Seven Alphabet ProbeCost
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

variable {D₀ : ∀ s, Family bits (p s) (g s)}

structure DataRows (src : S → Data) (e : ∀ s, EdgeData bits (p s) (g s)) : Prop where
  get : ∀ {X : Type} {r : X → Data} (z : X → S), Output r (fun x => src (z x)) →
    ∀ i : ∀ x, Fin (g (z x)), Value r (fun x => (i x).val) →
    ∀ j : ∀ x, Fin (p (z x)), Value r (fun x => (j x).val) →
    Fixed r (fun x => e (z x) (i x) (j x))

structure Roster (src : S → Data) (D₀ : ∀ s, Family bits (p s) (g s)) : Prop where
  edges : Value src g
  packets : Value src p
  ab : DataRows src (fun s => (D₀ s).ab)
  bc : DataRows src (fun s => (D₀ s).bc)
  ac : DataRows src (fun s => (D₀ s).ac)

open TorusCost (endpointAt)
variable {G : ∀ s, Tripartite (Fin (n s)) (g s)}
  {c : ∀ s, Fin (n s) → Fin (p s) → Bits bits}

theorem names (a : TorusCost.Plan src G) (h : WordPrint.Codes src c) (t : Torus.Side) :
    DataRows src (fun s => Tripartite.encode (c s) (TorusCost.pair (G s) t)) := by
  constructor
  intro X r z b i q j v
  have k (f : Bool) := h z b (fun x => endpointAt (G (z x)) t f (i x))
    ((a.endpt t f).atRow z b i q) j v
  exact (Fixed.vector (k false)).pair (Fixed.vector (k true))

theorem roster (a : TorusCost.Plan src G) (v : Value src p) (h : WordPrint.Codes src c) :
    Roster src (fun s => (G s).family (c s)) :=
  ⟨a.count,v,names a h 0,names a h 1,names a h 2⟩
end FccHP.Physical
