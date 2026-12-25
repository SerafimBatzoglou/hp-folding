module

public import FccHP.SplitTransport
public import FccHP.ExpanderPowers

/-! The only graph input left here is a regular family at powers of one
fixed base, with one edge crossing the cut per minority vertex. -/
@[expose] public section
namespace FccHP.Clause.Split
variable {v l D : ℕ} {F : Formula v l} {x y : Occ l}
  {W : Wiring l D} {a : Fin v → Bool} {u : Occ l → Bool}

open Expander
open Coding Graded Seven Tripartite
variable {J K r : ℕ} {vars len : Fin J → ℕ}
  {A : ∀ i, Formula (vars i) (len i)} {R : ∀ i, Wiring (len i) D}

theorem from_powers {c : ℕ} (A : ∀ i, Formula (vars i) (len i)) (hJ : 0 < J)
    (valid : ∀ i, 0 < len i) (base : 1 < c) (P : Powers c D) (h : ∀ t, Cuts (P t)) (K u : ℕ) :
    Guarantee A (fun i => wire (allSizes base P) (A i)) K
      (parameter J (target (c*D) K) u) (parameter_ok J (target (c*D) K) u).1 :=
  from_library A hJ valid (allSizes base P) (all_cuts base h) K u

end FccHP.Clause.Split
