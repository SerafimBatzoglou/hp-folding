module

public import FccHP.ExpanderPrime
public import FccHP.SplitPowers

/-! No graph, cut, or occurrence-bound premise remains. Each nonempty
three-literal formula may use unrestricted repetitions. -/
@[expose] public section
namespace FccHP.Clause.Split
variable {v l D : ℕ} {F : Formula v l} {x y : Occ l}
  {W : Wiring l D} {a : Fin v → Bool} {u : Occ l → Bool}

open Expander
open Coding Graded Seven Tripartite
variable {J K r : ℕ} {vars len : Fin J → ℕ}
  {A : ∀ i, Formula (vars i) (len i)} {R : ∀ i, Wiring (len i) D}

abbrev degree := 449^8*449^4

def graphs : Library degree := allSizes (by decide : 1 < 449^8) sequence

theorem cuts (n : ℕ) : Cuts (graphs n) :=
  all_cuts (by decide : 1 < 449^8) sequence_cuts n

def routers (A : ∀ i, Formula (vars i) (len i)) (i : Fin J) := wire graphs (A i)

theorem unrestricted_family (A : ∀ i, Formula (vars i) (len i)) (hJ : 0 < J)
    (valid : ∀ i, 0 < len i) (K u : ℕ) :
    Guarantee A (routers A) K (parameter J (target degree K) u)
      (parameter_ok J (target degree K) u).1 :=
  from_library A hJ valid graphs cuts K u

end FccHP.Clause.Split
