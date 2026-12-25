module

public import HP3D.StripPixels

/-! Finish a lane certificate with two rays in negative y. Check thirteen positions per ray and the diagonal rung in the oblique FCC coordinates. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

def dir := pt 0 (-1) 0

def rayOk (M i : ℕ) : Bool :=
  (List.range 13).all fun n => M.testBit (pixel (ray (point i) dir n))

def adjacent (x y : Cell) : Bool := decide (Adj (site x) (site y))

theorem adj_iff {x y : Cell} : adjacent x y = true ↔ Step x y :=
  decide_eq_true_iff

def terminal (M i j : ℕ) :=
  (decide (point i 0 ≠ point j 0) || decide (point i 2 ≠ point j 2)) &&
  adjacent (point i) (point j) &&
  (adjacent (point i + dir) (point j) || adjacent (point i) (point j + dir)) &&
  rayOk M i && rayOk M j

variable {M i j : ℕ}

theorem covers (h : rayOk M i = true) : Set.range (ray (point i) dir) ⊆ zone M := by
  rintro _ ⟨n,rfl⟩
  constructor
  · have := visible i
    simp [ray,dir,screen] at this ⊢
    omega
  have a := List.all_eq_true.mp h (min 12 n) (List.mem_range.mpr (by omega))
  have d : pixel (ray (point i) dir n) = pixel (ray (point i) dir (min 12 n)) := by
    simp [pixel,ray,dir,point]
    omega
  rw [d]
  exact a

theorem rays (h : terminal M i j = true) :
    Travel (zone M) (point i) (point j) 3 := by
  simp only [terminal,Bool.and_eq_true,Bool.or_eq_true,adj_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨u,b⟩,c⟩,d⟩,e⟩ := h
  have p : Ports (point i) (point j) dir := by
    refine ⟨by unfold Step Adj dir; decide,b,c,?_⟩
    rcases u with x|x
    · exact ray_apart 0 x rfl
    exact ray_apart 2 x rfl
  exact fun n a => (p.connect n a).mono (Set.union_subset (covers d) (covers e)) le_rfl

end Detour

end HP3D.Profile.Runs.Strip
