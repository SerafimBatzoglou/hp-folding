module

public import FccHP.RotationStages

/-! The number of iterations is unary. All intermediate tables have quadratic length, with coefficients depending only on the fixed seed. -/
@[expose] public section
namespace FccHP.Rotation
open Port (endpoint Fast)
open Expander (Seed Powers)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N D m n t i j q : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

noncomputable def budget (q : ℕ) : Polynomial ℕ :=
  let u := Polynomial.X
  let v := Polynomial.C (q^8) * u
  let d := Polynomial.C (q^4)
  u+1+(v+1+(v*d)*(v+d))

theorem bound (h : 1 < q^8) (H : Seed q) (N i : ℕ) (e : i < N) :
    (stage H N i).length ≤ (budget q).eval (Orbit.clock N (stage H N 0)).length := by
  have p := Expander.cap h (show 0 < N by omega)
  let x := (Orbit.clock N (stage H N 0)).length
  have a : N ≤ x := by unfold x; rw [Orbit.clock_length]; omega
  have z : (q^8) ^ min i (Nat.clog (q^8) N) ≤ (q^8) * x :=
    (Nat.pow_le_pow_right (by omega : 0 < q^8) (min_le_right _ _)).trans
      (p.trans (Nat.mul_le_mul_left _ a))
  refine (size_le _ _).trans ?_
  simp only [budget,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,
    Polynomial.eval_C,Polynomial.eval_mul]
  gcongr

noncomputable def process (h : 1 < q^8) (H : Seed q) : Orbit.Process ℕ where
  rounds := id
  data := stage H
  space := budget q
  size := bound h H

def target (a : Data) := get a 0
def generate (H : Seed q) (a : Data) :=
  table (target a) (Expander.tower H (Nat.clog (q^8) (target a)))

theorem output (h : 1 < q^8) (H : Seed q) (a : Data) :
    (process h H).value (target a) = generate H a := level h H (target a)

end FccHP.Rotation
