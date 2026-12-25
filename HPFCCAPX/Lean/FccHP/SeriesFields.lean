module

public import FccHP.SeriesEach

/-! The existing unary wire representation, Boolean bits, and empty strings are directly producible. -/
@[expose] public section
namespace FccHP.Series
open Scan NPComplete.CookLevin
open Format (Data)
variable {S T : Type} {b c d k l m n : ℕ}

variable {C : Context S} {f : S → ℕ}

theorem cell_unary (n i : ℕ) : cell (Format.unaries n) i = flag (i < n) := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ j =>
      change cell (Format.unaries n) j = _
      rw [ih]
      exact if_congr Nat.succ_lt_succ_iff.symm rfl rfl

theorem unary (p : Num C l f) (h : l < 50) :
    Word C (max l 1) 50 (fun s => Format.unaries (f s)) := by
  constructor
  · exact (p.add (const C 1)).congr fun s => (Format.length_nat (f s)).symm
  intro i v
  exact ((v.lt p).widen (by omega : max 50 (l+1) ≤ 50)).congr fun _ =>
    (cell_unary _ _).symm

theorem empty (C : Context S) : Word C 0 0 (fun _ => []) :=
  ⟨const C 0,fun _ _ => (const C 0).congr fun _ => (past [] _ (Nat.zero_le _)).symm⟩

theorem one {g : S → Bool} (p : Num C l (fun s => (g s).toNat)) :
    Word C 0 (max 50 (l+1)) (fun s => [g s]) := by
  refine ⟨const C 1,?_⟩
  intro i v
  apply ((v.eq (const C 0)).mul p).congr
  intro s
  cases i s with
  | zero => simp [flag,cell]
  | succ j => rw [past _ _ (by simp)]; simp [flag]

theorem literal (C : Context S) (v : Bool) : Word C 0 50 (fun _ => [v]) :=
  one (g := fun _ => v) (const C v.toNat)

end FccHP.Series
