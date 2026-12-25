module

public import FccHP.VerifierProtected

/-! An explicit cubic bound on all wires and tests before amplification. -/
@[expose] public section
namespace FccHP.Verifier
open Iterate Protect
variable {V I X Y : Type} {n t N : ℕ}

def volume (t n p q : ℕ) :=
  (t+n+(p*((t+1)*p)+q)) + ((n+1+(p*p+(p*(t*p)+q*p)))+q) +
    ((n+1+(p*p+(p*(t*p)+q*p)))+q)*4

def budget (t n : ℕ) := 4000*(t+n+1)^3

theorem cubic (t n p q : ℕ) (h : p ≤ 8*t) (g : q ≤ 64*t^2) :
    volume t n p q ≤ budget t n := by
  apply le_trans (b := volume t n (8*t) (64*t^2))
  · unfold volume
    gcongr
  unfold volume budget
  ring_nf
  omega

namespace Circuit
variable (C : Circuit t n)

theorem size_eq : C.source.size = volume t n (prime t) (length t) := rfl

theorem size (pos : 0 < t) : C.source.size ≤ budget t n := by
  rw [C.size_eq]
  exact cubic t n _ _ ((fit t).trans (width_bounds pos).2) (length_bound pos)

theorem tests_size (pos : 0 < t) (h : 0 < N) :
    (C.tests N).size ≤ (2*budget t n)^Iterate.exponent N * budget t n := by
  have e := C.exact_source pos
  have s := C.size pos
  have u : C.source.tests ≤ budget t n := (Nat.le_add_left _ _).trans s
  apply (amplified_size e.pos e.enough h).trans
  gcongr

end Circuit
end FccHP.Verifier
