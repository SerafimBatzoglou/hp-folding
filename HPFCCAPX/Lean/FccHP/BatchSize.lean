module

public import FccHP.BatchUpdate

/-! Charge every already written row to the output bound of the same row machine at a common input length. -/
@[expose] public section
namespace FccHP.Batch
open Port (endpoint Fast)
open Program
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

variable {f : Data → Data}

theorem packLen (j : ℕ) (a b : Data) :
    (pack j a b).length = j+1+(a.length+1+(a.length+b.length)) := by
  have w (n : ℕ) : (unaries n).length = n+1 := Format.length_nat _
  simp only [pack,List.length_append,w]

theorem accLen (p : TM0ComputableInPolyTime id id f) (a : Data) (i L : ℕ)
    (h : i+1+a.length ≤ L) :
    (acc f a i).length ≤ i*(L+p.time.eval L) := by
  induction i with
  | zero => simp [acc]
  | succ i ih =>
    have e : (request i a).length ≤ L := by
      rw [request,List.length_append,show (unaries i).length = i+1 from Format.length_nat _]
      omega
    have w := (Source.machine_output p (request i a) L e).1
    rw [acc,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) w

noncomputable def budget (p : Polynomial ℕ) : Polynomial ℕ :=
  let x := Polynomial.X
  x+1+(x+1+(x+x*(x+p)))

theorem size (p : TM0ComputableInPolyTime id id f) (a : Data) (n i : ℕ) (h : i < n) :
    (state f a i).length ≤ (budget p.time).eval (Orbit.clock n (state f a 0)).length := by
  let x := (Orbit.clock n (state f a 0)).length
  have q : i+1+a.length ≤ x := by
    unfold x
    rw [Orbit.clock_length,state,packLen]
    omega
  have r := (accLen p a i x q).trans (Nat.mul_le_mul_right _ (by omega : i ≤ x))
  change (state f a i).length ≤ (budget p.time).eval x
  rw [state,packLen]
  simp only [budget,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_X]
  omega

end FccHP.Batch
