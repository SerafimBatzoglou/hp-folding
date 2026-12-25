module

public import FccHP.OrbitClock

/-! Obtain an iteration plan from a polynomial bound on payload size. The round count itself is part of the input. -/
@[expose] public section
namespace FccHP.Orbit
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

variable {X : Type}

structure Process (X : Type) where
  rounds : X → ℕ
  data : X → ℕ → Data
  space : Polynomial ℕ
  size : ∀ x i, i < rounds x → (data x i).length ≤
    space.eval (clock (rounds x) (data x 0)).length

namespace Process
variable (P : Process X)

def src (x : X) := clock (P.rounds x) (P.data x 0)

def payload (x : X) (i : ℕ) := clock (P.rounds x-i) (P.data x i)

def value (x : X) := P.data x (P.rounds x)

theorem count_le (x : X) : P.rounds x ≤ (P.src x).length := by
  rw [src,clock_length]
  omega

noncomputable def plan : Plan P.src where
  rounds := P.rounds
  data := P.payload
  count := Polynomial.X
  space := Polynomial.C 2 * (Polynomial.X + 1) + 1 + P.space
  timeBound x := by rw [Polynomial.eval_X]; exact P.count_le x
  size x i h := by
    simp only [payload,clock_length,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_one,Polynomial.eval_X]
    exact Nat.add_le_add (by have := P.count_le x; omega) (P.size x i h)

theorem framing (x : X) (i : ℕ) :
    frame (P.payload x) (P.rounds x) i = mark (P.rounds x-i) (P.data x i) := by
  simp [frame,mark,payload]

theorem start : Nonempty P.plan.Start := by
  obtain ⟨w⟩ := writer 0
  let r := fun x => (Format.unaries (P.rounds x),P.data x 0)
  refine ⟨Keep.retype w r (fun _ => rfl) ?_⟩
  intro x
  change advance 0 (r x) = frame (P.payload x) (P.rounds x) 0
  simp [advance,r,framing,show (Format.unaries (P.rounds x)).length = P.rounds x+1
    from Format.length_nat _]

end Process
end FccHP.Orbit
