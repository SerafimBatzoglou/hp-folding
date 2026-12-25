module

public import FccHP.PhysicalLookup

/-! A pair is the decoded candidate exactly when the A and C probes at bit zero both return their requested side packets. -/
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

variable {D₀ : ∀ s, Family bits (p s) (g s)}
variable {x : S → ℕ → Site} {y : S → Site}
open Family (gap)
variable {i₀ : ∀ s, Inner (g s) (p s)} {j₀ : ∀ s, Side (g s) (p s)}

variable {l₀ : ∀ s, Side (g s) (p s)}

theorem candidate (a : Roster src D₀) (u : 0 < bits) (z : Path src x)
    (b : Value src (fun s => (i₀ s).1.val)) (c : Value src (fun s => (i₀ s).2.val))
    (e : Value src (fun s => (j₀ s).1.val)) (f : Value src (fun s => (j₀ s).2.val))
    (h : Value src (fun s => (l₀ s).1.val)) (k : Value src (fun s => (l₀ s).2.val)) :
    Holds src (fun s => (D₀ s).candidate u (x s) (i₀ s) = some (j₀ s,l₀ s)) := by
  have d := a.ac.get id (input src) (fun s => (i₀ s).1) b (fun s => (i₀ s).2) c
  let A := fun w : Bits bits × Bits bits => Test.A (w.1 ⟨0,u⟩)
  let C := fun w : Bits bits × Bits bits => Test.C (w.2 ⟨0,u⟩)
  have left := fun t => lookup (i₀ := i₀) (j₀ := j₀) a u z b c e f t
  have right := fun t => lookup (i₀ := i₀) (j₀ := l₀) a u z b c h k t
  let F := fun (w : Bits bits × Bits bits) s =>
    (D₀ s).lookup u (x s) (i₀ s) ⟨0,u⟩ (A w) = some (j₀ s) ∧
    (D₀ s).lookup u (x s) (i₀ s) ⟨0,u⟩ (C w) = some (l₀ s)
  have r : Holds src (fun s => F ((D₀ s).pair (i₀ s)) s) :=
    d.value (fun w s => mark (F w s)) (fun w => (left (A w)).and (right (C w)))
  refine r.iff ?_
  intro s
  simp [Family.candidate,F,A,C,Option.bind_eq_some_iff]
end FccHP.Physical
