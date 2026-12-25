module
public import TriAPX.OpenEnds

/-! On one literal HP word, every displaced unit, with both long P
runs included, attains the unrestricted optimum. -/
@[expose] public section
namespace TriAPX
open Finset

namespace Triples
variable {α : Type} [Fintype α] (B : Triples (α × Bool)) {P : Route} {x y : ℤ}

def along (h : P.Access x y) : Fold B.word where
  pos i := P.rays x y ((i.val : ℤ)-B.spelling.pad)
  avoid := by
    intro i j e
    have := h.simple e
    exact Fin.ext (by omega)
  step i j e := by
    rw [show (j.val : ℤ)-B.spelling.pad = (i.val : ℤ)-B.spelling.pad+1 by omega]
    exact h.step _

theorem along_agrees (h : P.Access x y) (len : (B.s : ℤ) = P.len) :
    B.Agrees P (B.along h) := by
  intro i a b
  exact P.rays_eq x y (by omega) (by omega)

end Triples

namespace Slots.Outer
variable {k : ℕ} {T : ℤ} (A B : Outer k T)
local notation "e₀" => 25*spanBudget k T

theorem access : A.slide.Access (-e₀) e₀ := by
  have u := A.budget_pos
  refine ⟨A.slide_ends.1,A.slide_ends.2,by omega,?_⟩
  intro z m h
  have t := (A.slide_clear m).2.2.mp h
  rw [A.slide_ends.1,A.slide_ends.2] at t
  rcases t with rfl|rfl <;> simp only <;> omega

def folded := A.slideText.along B.access

theorem realized (same : A.rack = B.rack) (radius : A.S.R = B.S.R) :
    A.slideText.Agrees B.slide (A.folded B) :=
  A.slideText.along_agrees B.access (A.displaced B same radius).length

theorem slide_optimal (same : A.rack = B.rack) (radius : A.S.R = B.S.R) :
    (A.folded B).score = ceiling A.slideText.word ∧
    optimum A.slideText.word = ceiling A.slideText.word :=
  (A.displaced B same radius).optimal A.slide_paired (A.realized B same radius)

theorem slide_value (same : A.rack = B.rack) (radius : A.S.R = B.S.R) :
    (A.folded B).score = ∑ a, (8*A.rack.markSize a+9) ∧
    optimum A.slideText.word = ∑ a, (8*A.rack.markSize a+9) := by
  have h := A.slide_optimal B same radius
  rw [A.slideText.full_value A.slide_paired] at h
  exact h

end Slots.Outer
end TriAPX
