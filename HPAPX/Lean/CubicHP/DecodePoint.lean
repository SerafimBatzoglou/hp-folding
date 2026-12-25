module

public import CubicHP.PointEvaluation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-! A deterministic nearest-evaluation decoder and its unique decoding radius. -/
@[expose] public section
namespace CubicHP.LongCode

open Mix
variable {X : Type} [Fintype X] [DecidableEq X]

/-- A list order and a fallback specify the tie rule explicitly. -/
structure Order (X : Type) where
  start : X
  items : List X
  full : ∀ x : X, x ∈ items

def scan (f : Proof X) (start : X) : List X → X
  | [] => start
  | x::xs =>
    let y := scan f start xs
    if distance f (atPoint x) ≤ distance f (atPoint y) then x else y

def decode (o : Order X) (f : Proof X) := scan f o.start o.items

theorem scan_min (f : Proof X) (s : X) (xs : List X) (a : X) (m : a ∈ xs) :
    distance f (atPoint (scan f s xs)) ≤ distance f (atPoint a) := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    rw [scan]
    rcases List.mem_cons.mp m with rfl|m
    · split <;> linarith
    · have h := ih m
      split <;> linarith

theorem unique (o : Order X) (f : Proof X) (x : X) (low : 4*distance f (atPoint x) < 1) :
    decode o f = x := by
  by_contra h
  have le := scan_min f o.start o.items x (o.full x)
  change distance f (atPoint (decode o f)) ≤ _ at le
  have t := mean_mono fun p => triangle (atPoint (decode o f) p) (f p) (atPoint x p)
  simp only [avg_add,cost_symm _ (f _)] at t
  have z := separation h
  unfold distance at le low z
  linarith

end CubicHP.LongCode
