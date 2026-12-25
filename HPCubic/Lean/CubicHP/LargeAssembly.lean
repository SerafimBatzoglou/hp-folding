module

public import CubicHP.LargeTime
public import CubicHP.Assembly

/-! Prescribe all large decisions. It remains to specify small decisions,
the physical walks and the finite certificates. -/
@[expose] public section
namespace CubicHP.Ratio
noncomputable section

namespace Double
open Circle Mixed

structure Choices where
  left : Policy
  right : Policy
  priceL : ℕ → ℕ
  priceR : ℕ → ℕ

def Choices.plans (q : Choices) (w : Word) : Plans :=
  ⟨choose (primary w) q.priceL q.left,choose (opposite w) q.priceR q.right⟩

def Choices.valid (q : Choices) (w : Word) :=
  Small (primary w) (Circle.size w) q.priceL q.left ∧
  Small (opposite w) (Circle.size w) q.priceR q.right

def Choices.timed (q : Word → Choices) :=
  Cost.Offer letters (fun w => Policy.menu (q w).left) ∧
  Cost.Offer letters (fun w => Policy.menu (q w).right)

theorem compile {q : Word → Choices} (h : Choices.timed q) :
    LocalTime (fun w => (q w).plans w) := by
  have inp : Cost.Input letters id := Cost.Writes.input _
  exact ⟨Cost.Query.choose (p := primary) (q := fun w => (q w).left)
      inp.primary (fun w => (q w).priceL) h.1,
    Cost.Query.choose (p := opposite) (q := fun w => (q w).right)
      inp.opposite (fun w => (q w).priceR) h.2⟩

end Double

def Remaining : Prop :=
  ∃ q : Word → Double.Choices, Double.Choices.timed q ∧
    (∀ w, cutoff ≤ minority w → (q w).valid w) ∧
    Physical (fun w => (q w).plans w)

theorem remaining_suffices (h : Remaining) : Target := by
  obtain ⟨q,t,v,f⟩ := h
  refine constructions_suffice ⟨fun w => (q w).plans w, Double.compile t, ?_, f⟩
  intro w k
  exact ⟨Double.valid (Suffix.left w) (v w k).1, Double.valid (Suffix.right w) (v w k).2⟩

end
end CubicHP.Ratio
