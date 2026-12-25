module

public import FccHP.VerifierRecovery

/-! A literal four-bit step code. Four unused codes denote the forbidden zero step. -/
@[expose] public section
namespace FccHP.StepCode
open Protect
variable {w : Word} {n : ℕ}

abbrev Steps (w : Word) := Fin (w.length-1) → Fin 16

def step : Fin 16 → Site :=
  ![(1,1,0), (1,-1,0), (-1,1,0), (-1,-1,0),
    (1,0,1), (1,0,-1), (-1,0,1), (-1,0,-1),
    (0,1,1), (0,1,-1), (0,-1,1), (0,-1,-1), 0,0,0,0]

def label (x : Site) :=
  ((List.finRange 16).find? (fun i => decide (step i = x))).getD 0

theorem code_ok (x : Site) (h : x ∈ dirs) : step (label x) = x :=
  (show ∀ x ∈ dirs, step (label x) = x by decide) x h

theorem step_ok : ∀ i : Fin 16, step i ∈ dirs ↔ i.val < 12 := by decide

def trace (s : Steps w) : ℕ → Site
  | 0 => 0
  | i+1 => trace s i + if h : i < w.length-1 then step (s ⟨i,h⟩) else 0

def points (s : Steps w) (i : ℕ) : Site := if i < w.length then trace s i else 0

def Valid (s : Steps w) :=
  (∀ i : Idx w, OnFCC (trace s i.val)) ∧
  (∀ i j : Idx w, trace s i.val = trace s j.val → i = j) ∧
  (∀ i j : Idx w, i.val+1 = j.val → Adj (trace s i.val) (trace s j.val))

instance (s : Steps w) : Decidable (Valid s) := by unfold Valid; infer_instance

def walk (s : Steps w) (h : Valid s) : Fold w :=
  ⟨fun i => trace s i.val,h.1,fun {_ _} => h.2.1 _ _,h.2.2⟩

theorem coord (s : Steps w) (h : Valid s) : (walk s h).coord = points s := by
  funext i
  simp [Fold.coord,walk,points]
end FccHP.StepCode
