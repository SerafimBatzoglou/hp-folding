module

public import FccHP.PhysicalMatch

/-! Identify the order of the physical decoder's side search exactly, including ties. -/
@[expose] public section
namespace FccHP.Physical
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Seven Alphabet ProbeCost
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}


abbrev Cell (M N : ℕ) := Fin M × Fin N

def rank (j : Cell M N) := j.2.val + N * j.1.val

theorem order (M N : ℕ) : Seven.grid M N = List.ofFn (finProdFinEquiv (m := M) (n := N)).symm := by
  rw [Seven.grid,List.ofFn_mul,List.flatMap_def,← List.ofFn_eq_map]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i =>
    congrArg List.ofFn (funext fun j => ?_)))
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change j.val + N*i.val = i.val*N+j.val
  rw [Nat.add_comm,Nat.mul_comm]

theorem first (p : Cell M N → Bool) (z : Cell M N) :
    (Seven.grid M N).find? p = some z ↔
      p z = true ∧ ∀ y, rank y < rank z → ¬p y = true := by
  let e := finProdFinEquiv (m := M) (n := N)
  have val (y : Cell M N) : (e y).val = rank y := rfl
  rw [order,List.find?_eq_some_iff_getElem]
  simp only [List.length_ofFn,List.getElem_ofFn,Bool.not_eq_true]
  constructor
  · rintro ⟨h,i,b,rfl,q⟩
    refine ⟨h,fun y l => ?_⟩
    change (e y).val < (e (e.symm ⟨i,b⟩)).val at l
    rw [Equiv.apply_symm_apply] at l
    have t := q (e y).val l
    change (!p (e.symm (e y))) = true at t
    rw [Equiv.symm_apply_apply] at t
    simpa using t
  rintro ⟨h,q⟩
  refine ⟨h,(e z).val,(e z).isLt,e.symm_apply_apply z,fun j l => ?_⟩
  change (!p (e.symm ⟨j,l.trans (e z).isLt⟩)) = true
  simp only [Bool.not_eq_true']
  refine q _ ?_
  rw [← val,← val]
  exact (congrArg Fin.val (e.apply_symm_apply ⟨j,l.trans (e z).isLt⟩)).trans_lt l
end FccHP.Physical
