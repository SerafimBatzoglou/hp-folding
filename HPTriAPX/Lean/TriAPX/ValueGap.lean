module
public import TriAPX.Release

/-! Quantitative value separation. The remaining geometric inputs are
the physical layout and positive strip placements on this very word.
The gap hardness of the source and the complexity claims are separate. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {k : ℕ}

def highScore (f : Fold w) (k : ℕ) := (k-1)*ceiling w < k*f.score

theorem Below.reject {w : Word} {k : ℕ} (h : Below w k) (f : Fold w) : ¬highScore f k :=
  not_lt.mpr ((Nat.mul_le_mul_left _ f.le_optimum).trans h.2.2)

theorem high_of_saturation (large : 1 < k) (pos : 0 < ceiling w) (eq : optimum w = ceiling w)
    {f : Fold w} (near : Approx f 1 k) : highScore f k := by
  have h := near.2
  rw [eq] at h
  by_contra bad
  have t := Nat.mul_le_mul_left (k+1) (not_lt.mp (show ¬(k-1)*ceiling w < k*f.score from bad))
  have a := Nat.mul_le_mul_left k h
  rw [Nat.mul_left_comm k (k+1) f.score] at a
  have e : (k+1)*((k-1)*ceiling w)+ceiling w = k*(k*ceiling w) := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
    rw [hr,show 1+r-1 = r by omega]
    ring
  omega

namespace Triples.Inventory
variable {α : Type} [Fintype α] [DecidableEq α] {B : Triples (α × Bool)}
    {v n p d g b : ℕ} {P : Plan B.word} {F : Formula v n} {X : Variables B.word v}

theorem gap (I : B.Inventory n b) (A : P.Layout X F p d)
    (same : B.Paired) (fraction : 1 ≤ g) (period : 1936*d*g ≤ p)
    (draw : ∀ a, ∃ (f : Fold B.word) (S : Finset α), Nonempty (Strips f B.pairLabel S) ∧
      Sᶜ.card ≤ 4*(failures F a).card) :
    ((∃ a, failures F a = ∅) → optimum B.word = ceiling B.word) ∧
    (F.Far g → Below B.word (gapFactor d g b)) := by
  refine ⟨?_,I.below A fraction period⟩
  rintro ⟨a,yes⟩
  obtain ⟨f,S,⟨strips⟩,few⟩ := draw a
  have h := B.released same I.tags strips few
  rw [yes,card_empty,Nat.mul_zero,Nat.add_zero] at h
  exact le_antisymm (optimum_ceiling B.spelling.isolated) (h.trans f.le_optimum)

theorem distinguish (I : B.Inventory n b) (A : P.Layout X F p d)
    (same : B.Paired) (fraction : 1 ≤ g) (period : 1936*d*g ≤ p)
    (draw : ∀ a, ∃ (f : Fold B.word) (S : Finset α), Nonempty (Strips f B.pairLabel S) ∧
      Sᶜ.card ≤ 4*(failures F a).card)
    {f : Fold B.word} (near : Approx f 1 (gapFactor d g b)) :
    ((∃ a, failures F a = ∅) → highScore f (gapFactor d g b)) ∧
    (F.Far g → ¬highScore f (gapFactor d g b)) := by
  obtain ⟨yes,no⟩ := I.gap A same fraction period draw
  exact ⟨fun a => high_of_saturation (gapFactor_large A.positive fraction) I.nonzero (yes a) near,
    fun a => (no a).reject f⟩

end Triples.Inventory
end TriAPX
