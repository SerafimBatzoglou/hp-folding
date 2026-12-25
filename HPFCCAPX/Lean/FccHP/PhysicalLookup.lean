module

public import FccHP.PhysicalFirst

/-! A polynomial equality test for the decoder's first returned packet, in the original row-major order. -/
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

theorem lookup (a : Roster src D₀) (u : 0 < bits) (z : Path src x)
    (b : Value src (fun s => (i₀ s).1.val)) (c : Value src (fun s => (i₀ s).2.val))
    (e : Value src (fun s => (j₀ s).1.val)) (f : Value src (fun s => (j₀ s).2.val))
    (t : Test) : Holds src (fun s => (D₀ s).lookup u (x s) (i₀ s) ⟨0,u⟩ t = some (j₀ s)) := by
  have m := matchCost (i₀ := i₀) (j₀ := j₀) a u z b c e f t
  have y := f.add (a.packets.mul e)
  let H := fun s (j : Side (g s) (p s)) =>
    rank j < rank (j₀ s) → ¬hitTest (D₀ s) u (x s) (i₀ s) t j
  have h : Holds src (fun s => ∀ j, H s j) := by
    refine allCells (H := H) a.sides.edges a.packets ?_
    intro X r l w j q v
    have d := v.add ((reindex a.packets l w).mul q)
    have k := matchCost (i₀ := fun s => i₀ (l s)) (j₀ := j) (a.pull l w) u
      (pathPull z l w) (reindex b l w) (reindex c l w) q v t
    exact (holds (d.lt (reindex y l w))).implies k.not
  exact (m.and h).iff fun s => (lookup_iff _ _ _ _ _ _).symm
end FccHP.Physical
