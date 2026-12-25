module

public import FccHP.ProtectHadamard

/-! Deterministic nearest decoding by enumeration. Every symbol
error costs at least one quarter of its block, even in a tie. -/
@[expose] public section
namespace FccHP.Protect
variable {b t : ℕ}

def nearest (b : ℕ) (r : Bits (2^b)) : Symbol b :=
  ((List.finRange (2^b)).argmin (fun x => hammingDist (inner x) r)).getD 0

theorem minimal (x : Symbol b) (r : Bits (2^b)) :
    hammingDist (inner (nearest b r)) r ≤ hammingDist (inner x) r := by
  unfold nearest
  cases e : (List.finRange (2^b)).argmin (fun y => hammingDist (inner y) r) with
  | none =>
    have := List.mem_finRange x
    rw [List.argmin_eq_none.mp e] at this
    contradiction
  | some u =>
    exact List.le_of_mem_argmin (List.mem_finRange x) (m := u)
      (f := fun y => hammingDist (inner y) r) e

theorem error_cost {x : Symbol b} {r : Bits (2^b)} (bad : x ≠ nearest b r) :
    2^b ≤ 4*hammingDist (inner x) r := by
  have := distance bad
  have := minimal x r
  have := hammingDist_triangle_right (inner x) (inner (nearest b r)) r
  omega

abbrev Stream (b : ℕ) := Symbol b → Symbol b
abbrev Binary (b : ℕ) := Bits (2^b*2^b)

def concat (s : Stream b) : Binary b := fun j =>
  let p : Symbol b × Symbol b := finProdFinEquiv.symm j
  inner (s p.1) p.2

def block (r : Binary b) (x : Symbol b) : Bits (2^b) :=
  fun i => r (finProdFinEquiv (x,i))

def read (r : Binary b) : Stream b := fun x => nearest b (block r x)

theorem concat_apply (s : Stream b) (x i : Symbol b) :
    concat s (finProdFinEquiv (x,i)) = inner (s x) i := by simp [concat]

end FccHP.Protect
