module

public import FccHP.OrbitPlan

/-! Put a unary round counter in the first component. A single bit distinguishes completion from another round. -/
@[expose] public section
namespace FccHP.Orbit
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

open Series Scan

def clock (k : ℕ) (u : Data) := pairBits (Format.unaries k) u

theorem clock_length (k : ℕ) (u : Data) :
    (clock k u).length = 2*(k+1)+1+u.length := by
  rw [clock,pairBits_length,show (Format.unaries k).length = k+1 from Format.length_nat _]

theorem clock_eq (k : ℕ) (u : Data) :
    clock k u = Format.unaries (2*k+1) ++ [false] ++ u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,show 2*k+2+1 = 2*k+1+1+1 by omega]
    exact congrArg (fun s => true::true::s) ih

def mark (n : ℕ) (u : Data) := decide (0 < n) :: clock n u

def advance (δ : ℕ) (x : Data × Data) := mark (x.1.length-1-δ) x.2

theorem mark_spec {S : Type} (C : Context S) (δ : ℕ) :
    Series.Word C 3 53 (fun s => advance δ (C.u s,C.a s)) := by
  let n := fun s => (C.u s).length-1-δ
  have z : Num C 1 n := ((lengths C).1.sub (const C 1)).sub (const C δ)
  have v := ((const C 2).mul z).add (const C 1)
  have h := Series.unary v (by decide)
  have b := Series.one (g := fun s => decide (0 < n s)) (((const C 0).lt z).congr
    (fun s => by by_cases e : 0 < n s <;> simp [flag,e]))
  have w := ((b.append h (by decide)).append (literal C false) (by decide)).append
    (Keep.raw C true) (by decide)
  refine w.congr ?_
  intro s
  simp [advance,mark,clock_eq,Keep.select,n]

theorem writer (δ : ℕ) :
    Nonempty (TM0ComputableInPolyTime FccHP.Machine.pair id (advance δ)) :=
  Series.machine (mark_spec home δ) (by decide) (by decide)
end FccHP.Orbit
