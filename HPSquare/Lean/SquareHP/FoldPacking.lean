module

public import SquareHP.MatchingPlan

/-! Extract a packing of exactly the radii used by the input instance,
    using the single schedule of the unrestricted word. -/
@[expose] public section
namespace SquareHP

theorem Strip.Packing.radii {ι : Type} {I D : Finset ι} {n : ι → ℕ}
    {r s : ι → ℕ → ℤ} {p : ι → ℕ → Site} {v : ι → Site} {Q Z e : ℤ}
    (G : Strip.Packing I D n r p v Q Z e)
    (eq : ∀ i ∈ I, ∀ j, j < n i → r i j = s i j) : Strip.Packing I D n s p v Q Z e := by
  refine ⟨G.subset,G.unit,?_,?_,?_⟩
  · intro i m w j h
    rw [← eq i m j (by omega),← eq i m _ h]
    exact G.step i m w j h
  · intro i m w j h
    rw [← eq i m j h]
    exact G.fits i m w j h
  intro i m w k u z ne j h l a
  rw [← eq i m j h,← eq k u l a]
  exact G.apart i m w k u z ne j h l a

namespace Rails.Instance
variable (A : Instance)

def word := A.plan.word
def centers (f : Fold A.word) := A.plan.position A.start f
def axes (f : Fold A.word) := A.plan.heading A.start f
def error := A.plan.tolerance

theorem error_bounds : 0 ≤ A.error ∧ 10000*A.error ≤ A.s.etaZ := by
  obtain ⟨u,v⟩ := A.plan.precision_bound A.scaled A.bounded
  rw [A.scale_eq] at v
  exact ⟨u.le,A.s.fine_error v⟩

variable (f : Fold A.word)

theorem upper : f.score ≤ A.s.ceiling := A.s.score_le A.plan.program.schedule.tape f

def Packed (D : Finset ℕ) :=
  Strip.Packing A.stock.I D A.stock.len A.stock.rad (A.centers f) (A.axes f) A.stock.Q A.s.unitZ A.error

theorem packed (low : 672*(A.s.ceiling-f.score) < A.s.mobile) :
    ∃ D, A.Packed f D ∧ D.card*3 ≤ 400*(A.s.ceiling-f.score)+3*66690 := by
  obtain ⟨_,_,c,G⟩ := A.printed.extract (f := f) low A.scaled A.bounded A.large
  rw [A.strip_eq,A.scale_eq] at G
  exact ⟨_,G.radii (fun _ m _ h => A.at_piece m h),c⟩

def select (D : Finset ℕ) := (A.stock.diagram (A.centers f) (A.axes f) D A.error).decode

theorem read_packing {D : Finset ℕ} (G : A.Packed f D) :
    A.Feasible (A.select f D) ∧ A.s.q ≤ (A.select f D).card + 338 + 60*D.card :=
  A.wells A.error_bounds.1 A.error_bounds.2 G

theorem witness :
    ∃ M, A.Feasible M ∧ A.s.q ≤ M.card+8000*(A.s.ceiling-f.score)+4001738 := by
  by_cases low : 672*(A.s.ceiling-f.score) < A.s.mobile
  · obtain ⟨D,G,c⟩ := A.packed f low
    obtain ⟨m,b⟩ := A.read_packing f G
    exact ⟨_,m,by omega⟩
  have h : A.s.q ≤ 8000*(A.s.ceiling-f.score) := A.plan.high_loss f low
  exact ⟨∅,A.empty_feasible,by omega⟩

end Rails.Instance
end SquareHP
