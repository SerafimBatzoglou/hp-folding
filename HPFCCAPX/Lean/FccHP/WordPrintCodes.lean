module

public import FccHP.WordPrintGroups

/-! A code table is available when its fixed-length output bits can be read from computed vertex and packet indices. -/
@[expose] public section
namespace FccHP.WordPrint
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Seven Alphabet
open Format (Input)
open Column (reindex Read)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {bits : ℕ} {p g d : S → ℕ} {pos : 0 < bits}

open Format (letters)
open TorusCost (endpointAt)

variable {G : ∀ s, Tripartite (Fin (n s)) (g s)}
  {c : ∀ s, Fin (n s) → Fin (p s) → Bits bits}

def Codes (src : S → Data) (c : ∀ s, Fin (n s) → Fin (p s) → Bits bits) :=
  ∀ {X : Type} {r : X → Data} (z : X → S), Output r (fun x => src (z x)) →
  ∀ i : ∀ x, Fin (n (z x)), Value r (fun x => (i x).val) →
  ∀ j : ∀ x, Fin (p (z x)), Value r (fun x => (j x).val) →
    Digits r (fun x => c (z x) (i x) (j x))

def bank (u : 0 < bits) (G : Tripartite (Fin N) M) (c : Fin N → Fin K → Bits bits)
    (t : Torus.Side) (act : Bits bits → Bits bits → Actions bits) (i : Fin M) :=
  stream (fun j => packet u (act (c (endpointAt G t false i) j) (c (endpointAt G t true i) j)))

theorem emit (u : 0 < bits) (a : TorusCost.Plan src G) (v : Value src p)
    (b : Value src d) (h : Codes src c) (t : Torus.Side)
    (act : Bits bits → Bits bits → Actions bits) :
    Output src (fun s => padded (seven bits u) (d s) (List.ofFn (bank u (G s) (c s) t act))) := by
  apply rows _ a.count v b (fun s i j => packet u
    (act (c s (endpointAt (G s) t false i) j) (c s (endpointAt (G s) t true i) j)))
  intro X r z w i q j l
  have k (f : Bool) := h z w (fun x => endpointAt (G (z x)) t f (i x))
    ((a.endpt t f).atRow z w i q) j l
  exact lookup (k false) (k true) (fun x y => letters (printed u (act x y)))

theorem idleCost (u : 0 < bits) (a : Value src g) (v : Value src p) (b : Value src d) :
    Output src (fun s => padded (seven bits u) (d s)
      (List.ofFn (fun _ : Fin (7*g s) => Family.idleList u (p s)))) :=
  rows _ ((constant _ 7).mul a) v b (fun _ _ _ => idle u) (fun _ _ _ _ _ _ => literal _ _)

end FccHP.WordPrint
