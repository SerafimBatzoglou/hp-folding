module

public import FccHP.StepCodeOrigin

/-! Accept exactly step strings realizing folds, with their exact scores. Encode every unrestricted optimum. -/
@[expose] public section
namespace FccHP.StepCode
open Protect
variable {w : Word} {n : ℕ}

def size (w : Word) := (w.length-1)*4

def four : Bits 4 ≃ Fin 16 := (Iterate.booleans 4).symm.trans (pack 4)

def parse (w : Word) (b : Bits (size w)) : Steps w := fun i =>
  four (fun j => b (finProdFinEquiv (i,j)))

def emit (w : Word) (s : Steps w) : Bits (size w) := fun i =>
  let u : Fin (w.length-1) × Fin 4 := finProdFinEquiv.symm i
  four.symm (s u.1) u.2

theorem read_emit (s : Steps w) : parse w (emit w s) = s := by
  funext i
  simp [parse,emit]

def verify (w : Word) (b : Bits (size w)) :=
  if h : Valid (parse w b) then some (walk _ h).score else none

theorem verified {b : Bits (size w)} (e : verify w b = some n) :
    ∃ f : Fold w, f.coord = points (parse w b) ∧ f.score = n := by
  unfold verify at e
  split at e
  · rename_i h
    exact ⟨walk _ h,coord _ h,Option.some.inj e⟩
  contradiction

theorem every (f : Fold w) : verify w (emit w (record f)) = some f.score := by
  rw [verify,read_emit,dite_eq_left (valid f),score]

theorem optimal (w : Word) :
    (∃ b, verify w b = some (optimum w)) ∧
    ∀ b n, verify w b = some n → n ≤ optimum w := by
  refine ⟨⟨_,every (best_exists w).choose⟩,?_⟩
  intro b n e
  obtain ⟨f,_,rfl⟩ := verified e
  exact f.le_optimum
end FccHP.StepCode
