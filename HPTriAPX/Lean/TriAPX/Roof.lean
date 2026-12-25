module
public import TriAPX.Shortcut

/-! The only short paths needed to attach the three large frames.
The final contact lands on the second boundary piece of the roof. -/
@[expose] public section
namespace TriAPX
open Finset

structure Roof (w : Word) (k : ℕ) where
  unit : Fin 3 → Frame w k
  patch : GuardPair w k
  origin : Idx w
  start : origin.val ≤ (unit 0).start
  ordered : ∀ i j, i < j → (unit i).finish < (unit j).start
  approach : (unit 1).finish < patch.front.lo
  lead : patch.front.hi < (unit 2).start
  left : (unit 2).A.rear.hi < patch.rear.lo
  right : patch.rear.hi < (unit 2).B.rear.lo

namespace Roof
variable {w : Word} {k s : ℕ} {f : Fold w} {E R : ℤ} (U : Roof w k)

def entry := (U.unit 0).A.cost U.origin.val
def bridge := (U.unit 1).A.cost (U.unit 0).A.rear.lo
def approachCost := U.patch.cost (U.unit 1).A.rear.lo
def cost := U.entry + U.bridge + U.approachCost

structure Sized (E R : ℤ) : Prop where
  unit : ∀ i, (U.unit i).Sized E R
  budget : U.cost ≤ E

theorem reached (sz : U.Sized E R) {P : Fin 3 → ContactPair f}
    (h : ∀ i, (U.unit i).Captured (P i)) {a : Edge w} (link : U.patch.Link f a) :
    f.pos a.2 ∈ (P 2).circuit.rim ∧ gauge (f.pos a.2-f.pos U.origin) ≤ E ∧
      ∀ i, ∃ z ∈ (P i).circuit.rim, gauge (z-f.pos U.origin) ≤ E := by
  have y := h 0
  have z := h 1
  have e₀ : gauge (f.pos (P 0).a.2 - f.pos U.origin) ≤ U.entry := by
    have a := (U.unit 0).A.shortcut y.first (le_refl _) U.start
      (p := f.pos U.origin) (t := 0) (by simp [gauge])
    rwa [zero_add] at a
  have u : (P 0).a.2.val ≤ (U.unit 0).finish := (le_max_left _ _).trans
    (show max (P 0).a.2.val (P 0).b.2.val ≤ _ by
      simpa only [ContactPair.last,Fin.val_max] using y.ends.2.2.2)
  have v : (P 1).a.2.val ≤ (U.unit 1).finish := (le_max_left _ _).trans
    (show max (P 1).a.2.val (P 1).b.2.val ≤ _ by
      simpa only [ContactPair.last,Fin.val_max] using z.ends.2.2.2)
  have u₁ := u.trans (U.ordered 0 1 (by decide)).le
  have v₁ := v.trans U.approach.le
  have e₁ : gauge (f.pos (P 1).a.2 - f.pos U.origin) ≤ U.entry + U.bridge :=
    (U.unit 1).A.shortcut z.first y.first.second.1 u₁ e₀
  have e₂ : gauge (f.pos a.2 - f.pos U.origin) ≤ E :=
    (U.patch.shortcut link z.first.second.1 v₁ e₁).trans sz.budget
  have r := (h 2).patch U.left U.right link
  refine ⟨r,e₂,?_⟩
  have b : 0 ≤ U.bridge := by
    have := y.first.second.1
    have := z.first.first.1.trans z.first.first.2
    unfold Frame.start at u₁
    unfold bridge GuardPair.cost
    omega
  have c : 0 ≤ U.approachCost := by
    have := z.first.second.1
    have := link.first.1.trans link.first.2
    unfold approachCost GuardPair.cost
    omega
  have t : U.entry + U.bridge + U.approachCost ≤ E := sz.budget
  intro i
  fin_cases i
  · exact ⟨_,(P 0).exit,e₀.trans (by omega)⟩
  · exact ⟨_,(P 1).exit,e₁.trans (by omega)⟩
  exact ⟨_,r,e₂⟩

end Roof
end TriAPX
