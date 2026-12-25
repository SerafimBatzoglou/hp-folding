module

public import CubicHP.WalkSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Compile the walk into actual ternary constraints and combine its error bound with alphabet reduction. -/
@[expose] public section
namespace CubicHP.PortWalk

open Amplify LongCode
variable {A B V : Type}

def tables (a : Numbering A) (b : Numbering B) (d : ℕ) : Numbering (Table A B d) :=
  (Numbering.fin (d+1)).fn (((Numbering.fin d).fn a).fn b)

def trials (v : Numbering V) (a : Numbering A) (d : ℕ) :
    Numbering (Graph.Trial V A (steps d)) :=
  v.pair (((Numbering.fin (steps d)).fn a).pair (Numbering.fin (steps d)))

namespace System
variable [Inhabited A] [Nonempty V] (S : System V A B)
  (v : Numbering V) (a : Numbering A) (b : Numbering B) (d : ℕ)
def result := (S.power d).compile v (trials v a d) (tables a b d)

theorem perfect (x : V → B) (ok : S.base.Valid x) : (S.result v a b d).Sat :=
  (S.power d).complete_compile v _ _ _ (S.complete d x ok)

def rowFactor (a : Numbering A) (b : Numbering B) (d : ℕ) :=
  (a.n ^ steps d * steps d) * (Game.seeds (tables a b d)).n * Constraint.factor 10

def varFactor (a : Numbering A) (b : Numbering B) (d : ℕ) :=
  let t := (tables a b d).n
  let c := a.n ^ steps d * steps d
  2^t + c * 2^(t*t) + (c * (Game.seeds (tables a b d)).n * 2^10) * 11

theorem rows : (S.result v a b d).rows = v.n * rowFactor a b d := by
  unfold result rowFactor
  rw [Game.count_rows]
  change v.n * (a.n ^ steps d * steps d) * _ * _ = _
  simp only [Nat.mul_assoc]

theorem count_vars : (S.result v a b d).vars = v.n * varFactor a b d := by
  unfold result varFactor
  rw [Game.count_vars]
  have e : (trials v a d).n = v.n * (a.n ^ steps d * steps d) := rfl
  rw [e]
  ring

variable [Fintype V] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Inhabited B]

def obtainLabels (y : (S.result v a b d).State) :=
  (S.power d).back v (trials v a d) (tables a b d) y
def recover (y : (S.result v a b d).State) : V → B :=
  S.round b.order (S.obtainLabels v a b d y)

theorem sound_compile (D : ℕ) (mix : S.graph.Mixing) (size : Fintype.card B = 8)
    (y : (S.result v a b (stretch D)).State) (w : ℚ)
    (normal : w ≤ (24*(D:ℚ)^3)*S.base.error (S.recover v a b (stretch D) y))
    (small : (threshold:ℚ)*(S.result v a b (stretch D)).rate y < 1) :
    2*w ≤ (S.result v a b (stretch D)).rate y := by
  let z := S.obtainLabels v a b (stretch D) y
  exact compose_errors D (le_avg fun _ => cost_nn _ _) (le_avg fun _ => cost_nn _ _)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) normal
    (S.sound b.order mix size z)
    ((S.power (stretch D)).compiled_error v (trials v a (stretch D)) (tables a b (stretch D)) y)
    small

end System

end CubicHP.PortWalk
