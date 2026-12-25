module

public import FccHP.HalveCount

/-! The loop stores a unary count and a unary residual. Its current size is linear in the initial length. -/
@[expose] public section
namespace FccHP.Halve
open Orbit Series Scan NPComplete.CookLevin
open Format (Data unaries)
variable {n m k i : ℕ}

def val (a : Data) := a.length-1

def state (a : Data) (i : ℕ) := clock i (unaries (left (val a) i))

noncomputable def plan : Orbit.Plan (id : Data → Data) where
  rounds a := Nat.clog 2 (val a)
  data := state
  count := Polynomial.X
  space := Polynomial.C 3 * Polynomial.X + Polynomial.C 4
  timeBound a := by
    rw [Polynomial.eval_X]
    exact (bound _).trans (Nat.sub_le _ _)
  size a i h := by
    rw [state,clock_length,show (unaries (left (val a) i)).length = left (val a) i+1
      from Format.length_nat _,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_C]
    have p := small (val a) i
    have q := bound (val a)
    unfold val at *
    simp only [id]
    omega

def output (i n : ℕ) := decide (1 < n) :: clock i (unaries n)

theorem marked (a : Data) (i : ℕ) (e : i ≤ Nat.clog 2 (val a)) :
    frame (state a) (Nat.clog 2 (val a)) i = output i (left (val a) i) := by
  simp [frame,state,output,test _ e]

theorem write {S : Type} {C : Context S} {p q : S → ℕ}
    (v : Num C 5 p) (w : Num C 5 q) :
    Series.Word C 7 53 (fun s => output (p s) (q s)) := by
  have z := ((const C 2).mul v).add (const C 1)
  have h := Series.unary z (by decide)
  have b := Series.one (g := fun s => decide (1 < q s)) (((const C 1).lt w).congr
    (fun s => by by_cases e : 1 < q s <;> simp [flag,e]))
  have y := ((b.append h (by decide)).append (literal C false) (by decide)).append
    (Series.unary w (by decide)) (by decide)
  refine y.congr ?_
  intro s
  simp [output,clock_eq]
end FccHP.Halve
