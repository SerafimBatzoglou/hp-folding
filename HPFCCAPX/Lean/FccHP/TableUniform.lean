module

public import FccHP.TableQuery
public import Mathlib.Algebra.BigOperators.Fin

/-! Exact rational averages for the query choices and the mask triples. -/
@[expose] public section
namespace FccHP.Table
open Expander
theorem three (f : Fin 3 → ℚ) : avg f = (f 0 + f 1 + f 2)/3 := by
  simp [avg,Finset.expect_eq_sum_div_card,Fin.sum_univ_succ,add_assoc]

theorem four (f : Fin 4 → ℚ) : avg f = (f 0 + f 1 + f 2 + f 3)/4 := by
  simp [avg,Finset.expect_eq_sum_div_card,Fin.sum_univ_succ,add_assoc]

variable {A : Type} [Fintype A] [DecidableEq A]

variable {V : Type}

theorem internal_mean (loc : (A → Bit) → V) (read : V → Bit) :
    avg (fun i => avg (fun m : Masks A => miss (internal loc m i) read)) =
      total (read ∘ loc)/3 := by
  rw [three]
  simp only [avg_prod,internal,ask_miss,avg_const]
  rfl

theorem member_mean (loc : (A → Bit) → V) (read : V → Bit) (R : A → Bit) :
    avg (fun m : Masks A => miss (member loc R m.1) read) =
      shift (read ∘ loc) R 1 := by
  simp only [avg_prod,member,ask_miss,avg_const]
  rfl

variable {C : Type} [Fintype C] [DecidableEq C]

theorem cross_mean (loc : (A → Bit) → V) (aux : (C → Bit) → V)
    (π : C → A) (read : V → Bit) :
    avg (fun m : Masks A => avg (fun z : Masks C => miss (cross loc aux π m.1 z.1) read)) =
      projection π (read ∘ aux) (read ∘ loc) := by
  simp only [avg_prod,cross,ask_miss,avg_const]
  rfl

end FccHP.Table
