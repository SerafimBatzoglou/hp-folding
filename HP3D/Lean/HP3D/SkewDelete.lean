module

public import HP3D.SkewTally

/-! Charge all unused board sites at degree twelve, reduce the charge for holes to nine and recover missing-to-missing links within both faces. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

variable {n s W w : ℕ} {f : Bool} {F G : Fin n → List Bool} {a : Fin n → Fin s}
  {p δ : ℝ} {i : Fin n} {u : Site}

def both (w : ℕ) (F G : Fin n → List Bool) (a b : Fin n → Fin s) :=
  retained F w false a ∪ retained G w true b

theorem deletion (h : Fits w s F) (g : Fits w s G) (a b : Fin n → Fin s) :
    21*(size F+size G) + volume (missing F w false a) + volume (missing G w true b) ≤
      volume (both w F G a b) + 18*(cost F+cost G) +
      27*(4*(w*n)-(size F+size G)) + 84*(w+2*n) := by
  let D := lost F w false a ∪ lost G w true b
  have q := separate (a:=a) (b:=b) h g
  have m : Disjoint (lost F w false a) (lost G w true b) :=
    q.mono subset_union_right subset_union_right
  have o : Disjoint (retained F w false a) (retained G w true b) :=
    q.mono subset_union_left subset_union_left
  have r : both w F G a b ⊆ Board.slab w (2*n) := by
    intro x e
    rcases mem_union.mp e with y|y
    · exact (h.side (mem_union_left _ y)).1
    exact (g.side (mem_union_left _ y)).1
  have u : D ⊆ Board.slab w (2*n) \ both w F G a b := by
    intro x e
    rcases mem_union.mp e with y|y
    · refine mem_sdiff.mpr ⟨(h.side (mem_union_right _ y)).1,fun z => ?_⟩
      rcases mem_union.mp z with t|t
      · exact disjoint_left.mp distinct y t
      exact disjoint_left.mp q (mem_union_right _ y) (mem_union_left _ t)
    refine mem_sdiff.mpr ⟨(g.side (mem_union_right _ y)).1,fun z => ?_⟩
    rcases mem_union.mp z with t|t
    · exact disjoint_left.mp q (mem_union_left _ t) (mem_union_right _ y)
    exact disjoint_left.mp distinct y t
  have y := Missing.deletion r u (Subset.refl D) (fun _ v => by
    rcases mem_union.mp v with t|t <;> exact outside t)
  rw [show volume D = _ from volume_union m,show D.card = _ from card_union_of_disjoint m,
    counts_lost,counts_lost,show (both w F G a b).card = _ from card_union_of_disjoint o,
    Board.count,show w*(2*n)=2*(w*n) by ring] at y
  have k := Board.bulk w (2*n)
  rw [show w*(2*n)=2*(w*n) by ring] at k
  have c : volume (lost F w false a) = volume (missing F w false a) :=
    (Prism.place w false).count _ _
  have d : volume (lost G w true b) = volume (missing G w true b) :=
    (Prism.place w true).count _ _
  have := counts_retained F w false a
  have := counts_retained G w true b
  omega

end

end HP3D.Profile.Runs.Skew
