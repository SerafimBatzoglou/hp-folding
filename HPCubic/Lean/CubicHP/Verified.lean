module

public import CubicHP.TrackTripleEnd

/-! Close the nine remaining three-gap rules and the all-word theorem. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide.Ribbon Cost
noncomputable section

namespace Frontier.Interval.Edit

theorem twice_routes : TileRoutes [118,119] := by
  apply TileRoutes.of_family
  intro t v
  refine ⟨fun w o b a z =>
    let d := Job.mk w t v o b a z
    lineTwice (d.hitAt 2 2) (d.elapsed 3) (d.elapsed 4),?_,?_⟩
  · intro W y g i o b a z j m n p
    have e (k : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ k)
    have q (k l : ℕ) := hitAt_time (z := z) i t v o b m (Num.lit _ k) (Num.lit _ l)
    exact timeTwice (q 2 2) (e 3) (e 4) p
  intro w o b a z d h u
  exact u.1.twice_paid h (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using u.2)

theorem short_routes : TileRoutes [134,135] := by
  apply TileRoutes.of_family
  intro t v
  refine ⟨fun w o b a z =>
    let d := Job.mk w t v o b a z
    lineShort (d.hitAt 2 1) (d.elapsed 3) (d.elapsed 4),?_,?_⟩
  · intro W y g i o b a z j m n p
    have e (k : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ k)
    have q (k l : ℕ) := hitAt_time (z := z) i t v o b m (Num.lit _ k) (Num.lit _ l)
    exact timeShort (q 2 1) (e 3) (e 4) p
  intro w o b a z d h u
  exact u.1.short_paid h (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using u.2)

theorem across_routes : TileRoute 7 := by
  intro t v
  refine ⟨fun w o b a z =>
    let d := Job.mk w t v o b a z
    lineAcross (d.hitAt 0 1) (d.elapsed 1) (d.hitAt 2 1) (d.elapsed 3) (d.elapsed 4),?_,?_⟩
  · intro W y g i o b a z j m n p
    have e (k : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ k)
    have q (k l : ℕ) := hitAt_time (z := z) i t v o b m (Num.lit _ k) (Num.lit _ l)
    exact timeAcross (q 0 1) (e 1) (q 2 1) (e 3) (e 4) p
  intro w o b a z d h u
  exact u.1.across_paid h u.2

theorem rich_routes : TileRoute 143 := by
  intro t v
  refine ⟨fun w o b a z =>
    let d := Job.mk w t v o b a z
    lineRich (d.hitAt 0 1) (d.elapsed 1) (d.hitAt 2 1) (d.elapsed 3) (d.elapsed 4),?_,?_⟩
  · intro W y g i o b a z j m n p
    have e (k : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ k)
    have q (k l : ℕ) := hitAt_time (z := z) i t v o b m (Num.lit _ k) (Num.lit _ l)
    exact timeRich (q 0 1) (e 1) (q 2 1) (e 3) (e 4) p
  intro w o b a z d h u
  exact u.1.rich_paid h u.2

theorem trio_routes : TileRoutes [138,139] := by
  apply TileRoutes.of_family
  intro t v
  refine ⟨fun w o b a z =>
    let d := Job.mk w t v o b a z
    lineTrio (d.hitAt 0 1) (d.elapsed 1) (d.hitAt 1 1) (d.elapsed 2) (d.hitAt 2 1) (d.elapsed 3) (d.elapsed 4),?_,?_⟩
  · intro W y g i o b a z j m n p
    have e (k : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ k)
    have q (k l : ℕ) := hitAt_time (z := z) i t v o b m (Num.lit _ k) (Num.lit _ l)
    exact timeTrio (q 0 1) (e 1) (q 1 1) (e 2) (q 2 1) (e 3) (e 4) p
  intro w o b a z d h u
  exact u.1.trio_paid h (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using u.2)

theorem spaced_routes : TileRoute 8 := by
  intro t v
  refine ⟨fun w o b a z =>
    let d := Job.mk w t v o b a z
    lineSpaced (d.hitAt 0 1) (d.hitAt 0 2) (d.elapsed 1) (d.elapsed 2) (d.hitAt 2 1) (d.elapsed 3) (d.elapsed 4),?_,?_⟩
  · intro W y g i o b a z j m n p
    have e (k : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ k)
    have q (k l : ℕ) := hitAt_time (z := z) i t v o b m (Num.lit _ k) (Num.lit _ l)
    exact timeSpaced (q 0 1) (q 0 2) (e 1) (e 2) (q 2 1) (e 3) (e 4) p
  intro w o b a z d h u
  exact u.1.spaced_paid h u.2

theorem final_triples : TileRoutes afterRibbonTriples := by
  have eq : afterRibbonTriples = [7,8,118,119,134,135,138,139,143] := by decide +kernel
  rw [eq]
  intro k h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [across_routes,spaced_routes,twice_routes _ (by decide),twice_routes _ (by decide),
    short_routes _ (by decide),short_routes _ (by decide),trio_routes _ (by decide),
    trio_routes _ (by decide),rich_routes]

end Frontier.Interval.Edit

/-- One polynomial-time solver beats the required fraction of every
legal competitor, on every finite linear HP word. -/
theorem cubic_199_500 : Target := triples_suffice Frontier.Interval.Edit.final_triples

/-- The same result stated directly against the exact optimum. -/
theorem cubic_199_500_optimum :
    ∃ solve : (w : Word) → Fold w, Timed solve ∧
      ∀ w, 199 * optimum w ≤ 500 * (solve w).score :=
  against_optimum.mp cubic_199_500

end
end CubicHP.Ratio
