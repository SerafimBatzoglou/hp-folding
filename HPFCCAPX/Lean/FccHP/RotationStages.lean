module

public import FccHP.RotationStep

/-! After i steps the current order is exactly the base raised to the smaller of i and the target ceiling logarithm. -/
@[expose] public section
namespace FccHP.Rotation
open Port (endpoint Fast)
open Expander (Seed Powers)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N D m n t i j q : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

def stage (H : Seed q) (N i : ℕ) :=
  table N (Expander.tower H (min i (Nat.clog (q^8) N)))

theorem nextStage (h : 1 < q^8) (H : Seed q) (N i : ℕ) :
    step H (stage H N i) = stage H N (i+1) := by
  unfold step stage
  rw [(fields _ _).1,(fields _ _).2]
  by_cases e : i < Nat.clog (q^8) N
  · rw [min_eq_left e.le,min_eq_left e,ite_eq_left ((Nat.lt_clog_iff_pow_lt h).mp e),advance]
  rw [min_eq_right (not_lt.mp e),min_eq_right (by omega),ite_eq_right (not_lt.mpr (Nat.le_pow_clog h N))]

theorem level (h : 1 < q^8) (H : Seed q) (N : ℕ) :
    stage H N N = table N (Expander.tower H (Nat.clog (q^8) N)) := by
  have p : Nat.clog (q^8) N ≤ N :=
    (Nat.clog_anti_left (by decide : 1 < 2) h).trans (Halve.bound N)
  rw [stage,min_eq_right p]

theorem size_le (N : ℕ) (G : Map n D) :
    (table N G).length ≤ N+1+(n+1+(n*D)*(n+D)) := by
  have p (i : Fin (n*D)) :
      (endpoint (entries G i).1 (entries G i).2).length ≤ n+D := by
    have w (k : ℕ) : (unaries k).length = k+1 := Format.length_nat _
    rw [endpoint,List.append_nil,List.length_append,w,w]
    unfold entries nat
    have := (G (finProdFinEquiv.symm i)).1.isLt
    have := (G (finProdFinEquiv.symm i)).2.isLt
    dsimp
    omega
  unfold table rows
  rw [List.length_append,List.length_append,Series.size,
    show (unaries N).length = N+1 from Format.length_nat _,
    show (unaries n).length = n+1 from Format.length_nat _]
  refine Nat.add_le_add_left (Nat.add_le_add_left ?_ _) _
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => p i)

end FccHP.Rotation
