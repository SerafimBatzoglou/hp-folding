module

public import FccHP.FieldTableLift

/-! Store the size, the IDs of zero, one and the marker, and both complete arithmetic tables in row-major order. -/
@[expose] public section
namespace FccHP.FieldTable
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Tower QuadraticAlgebra
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {L : ∀ s, Level (k s)}

def cell (L : Level K) (b : Bool) (i : Fin (size K * size K)) : Fin (size K) :=
  let t : Fin (size K) × Fin (size K) := finProdFinEquiv.symm i
  L.number.symm (combine L b (L.number t.1) (L.number t.2))

def matrix (L : Level K) (b : Bool) := Access.array (cell L b)

def data (L : Level K) :=
  unaries (size K) ++ (unaries (idOf L 0) ++ (unaries (idOf L 1) ++
    (unaries (idOf L L.mark) ++ (matrix L false ++ matrix L true))))

theorem array_bound (f : Fin N → Fin M) : (Access.array f).length ≤ N*M := by
  induction N with
  | zero => simp [Access.array,Format.rows,Format.empty]
  | succ n ih =>
    rw [Access.cons,List.length_append,Format.length_nat,Nat.succ_mul]
    have w := ih (fun i => f i.succ)
    have := (f 0).isLt
    omega

def cap (q : ℕ) := (q+1) + 3*q + 2*(q*q*q)

theorem bound (L : Level K) (h : size K ≤ N) : (data L).length ≤ cap N := by
  have t (b : Bool) : (matrix L b).length ≤ N*N*N :=
    (array_bound (cell L b)).trans (Nat.mul_le_mul (Nat.mul_le_mul h h) h)
  have u (x : L.F) : idOf L x < N := (L.number.symm x).isLt.trans_le h
  have a (i : ℕ) : (unaries i).length = i+1 := Format.length_nat _
  have z := u 0
  have := u 1
  have v := u L.mark
  have f := t false
  have g := t true
  simp only [data,List.length_append,a,cap]
  omega

end FccHP.FieldTable
