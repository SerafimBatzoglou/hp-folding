module
public import TriAPX.GuardText

/-! Convert the purely numerical period, range and label isolation
checks into the hypotheses of the guard theorem. -/
@[expose] public section
namespace TriAPX.Triples.Run
open Finset
variable {α : Type} [Fintype α] {k : ℕ} {B : Triples α} (U : B.Run k)

theorem exclusive (mate : Fin k → α)
    (only : ∀ i z, B.tag (U.key i) = B.tag z → ∃ j, z = U.key j ∨ z = mate j) :
    U.bank.Reserved (univ.image fun j => B.mark (mate j)) := by
  intro x m z n e
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  obtain ⟨a,rfl,h⟩ := (B.matching (a := U.key i) n).mp e
  obtain ⟨j,p|p⟩ := only i a h
  · exact .inl (mem_image.mpr ⟨j,mem_univ _,congrArg B.mark p.symm⟩)
  exact .inr (mem_image.mpr ⟨j,mem_univ _,congrArg B.mark p.symm⟩)

def pair (mate : Fin k → α) (front rear : Segment)
    (only : ∀ i z, B.tag (U.key i) = B.tag z → ∃ j, z = U.key j ∨ z = mate j)
    (initial : ∀ i, front.lo ≤ B.firstH (U.key i) ∧ B.lastH (U.key i) ≤ front.hi)
    (final : ∀ i, rear.lo ≤ B.firstH (mate i) ∧ B.lastH (mate i) ≤ rear.hi)
    (order : front.hi < rear.lo) : GuardPair B.word k where
  bank := U.bank
  mate := univ.image fun j => B.mark (mate j)
  count := U.count.ge
  reserved := U.exclusive mate only
  front := front
  rear := rear
  initial := B.covers U.key initial
  final := B.covers mate final
  order := order

end TriAPX.Triples.Run
