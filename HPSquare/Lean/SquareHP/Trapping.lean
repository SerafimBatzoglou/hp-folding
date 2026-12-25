module

public import SquareHP.LocalCell

/-! Use the very same two global columns for the wall and the strip.
    A single spacer anywhere between the mobile guards suffices to put
    the entire local face region between the global brackets. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word}

structure Brackets (B : s.Program) (f : Fold B.schedule.tape.word) (x y : B.Entry f) : Prop where
  first : x ∈ B.good f
  last : y ∈ B.good f
  left : ∀ t, t ≤ 20 → B.loc (B.post f x t) < s.guards/2
  right : ∀ t, t ≤ 20 → s.width t - s.guards/2 ≤ B.loc (B.post f y t)
  order : B.loc (B.post f x 0) < B.loc (B.post f y 0)

theorem brackets (B : s.Program) (f : Fold B.schedule.tape.word)
    (low : 672*(s.ceiling-f.score) < s.mobile) : ∃ x y, B.Brackets f x y := by
  obtain ⟨x,hx,y,hy,w⟩ := B.guard_brackets f low
  exact ⟨x,y,hx,hy,fun t a => (w t a).1,fun t a => (w t a).2.1,(w 0 (by decide)).2.2.1⟩

namespace Brackets
variable {x y : B.Entry f} (U : B.Brackets f x y) (low : 672*(s.ceiling-f.score) < s.mobile)

noncomputable def wall : B.Cell f :=
  (B.aligned f).cell low U.first U.last U.order (l := 0) (h := 2) le_rfl (by decide) le_rfl

noncomputable def trap : B.Cell f :=
  (B.aligned f).cell low U.first U.last U.order (l := 6) (h := 18) (by decide) (by decide) (by decide)

theorem wall_outside : Disjoint (U.wall low).region (U.trap low).region :=
  Cell.stacked _ _ low (show 2 ≤ 6 by decide)

theorem wall_local {l : ℕ} (h : Block l) {i a : ℕ} (ok : i+1 < (B.centers f l).card)
    (off : a ≤ 2) : Disjoint (U.wall low).region (B.localCell f low h ok off).region := by
  apply Cell.stacked _ _ low
  change 2 ≤ l+a
  unfold Block at h
  omega

theorem trapped {i j a : ℕ} (h : Block 10) {r : Fin 5}
    (u : (B.grid f low h r).Holds i j)
    (left : s.guards/2 ≤ j) (right : j < s.width 10 - s.guards/2) (off : a ≤ 2) :
    (B.localCell f low h u.1 off).region ⊆ (U.trap low).region := by
  apply Cell.contains _ _ low
  · change 6 ≤ 10+a
    omega
  · change 10+a+2 ≤ 18
    omega
  intro m lm mh
  simp only [localCell,Aligned.cell,trap] at lm mh ⊢
  exact B.bracket_interval f low h U.first U.last U.left U.right u left right m
    (by omega) (by omega)

theorem open_row {m : ℕ} (a : 6 < m) (b : m < 18) {z : Site}
    (u : z ∈ f.openArc (B.post f x m) (B.post f y m)) :
    Flux.Clear (U.trap low).value z ∧ z ∈ (U.trap low).region :=
  (U.trap low).pair.inside B.tailed (U.trap low).separate a b u

end Brackets
end SquareHP.Rails.Size.Program
