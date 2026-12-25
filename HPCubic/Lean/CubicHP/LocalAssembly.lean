module

public import CubicHP.Ceilings

/-! The mixed plans are now fixed. Their timing, legal local choices,
marker counts and zero-payment estimates are proved. The remaining
price certificate concerns only a bounded finite family. -/
@[expose] public section
namespace CubicHP.Ratio

namespace LocalPlan

structure Reduced (r : Row) (b : Fin 2) (flag : Bool) (s : Fin 4) : Prop
    extends Failure r b flag s where
  sites : r.len ≤ 138
  targets : r.mass r.len ≤ 230
  count : marks r r.len ≤ 37
  bound : best r 0 s.val r.len ≤ 68
  prefixes : ∀ j ≤ marks r r.len, ∀ k ≤ r.len, best r 0 s.val k ≤ ceiling j

def Certificate : Prop :=
  ∀ (r : Row) (b : Fin 2) (flag : Bool) (s : Fin 4), ¬Reduced r b flag s

theorem check (h : Certificate) : FiniteLocal := by
  intro r b flag s a
  obtain ⟨x,y,z⟩ := a.limits
  exact h r b flag s ⟨a,x,y,a.mark_limit,z,fun _ j _ k => a.prefix_limit j k⟩

noncomputable section
open Circle

def decisions (w : Word) : Double.Choices :=
  ⟨decidePiece (primary w) (forward w) (price (primary w)),
    decidePiece (opposite w) (backward w) (price (opposite w)),
    price (primary w),price (opposite w)⟩

def plans (w : Word) := (decisions w).plans w

theorem timed : Double.Choices.timed decisions := by
  have input : Cost.Input letters id := Cost.Writes.input _
  exact ⟨Cost.Query.small (p := primary) (t := forward) input.primary input.front
      (fun w => price (primary w)),
    Cost.Query.small (p := opposite) (t := backward) input.opposite input.back
      (fun w => price (opposite w))⟩

theorem scans : Mixed.ScanTime plans := Mixed.compile (Double.compile timed)

theorem valid (f : FiniteLocal) (w : Word) : (decisions w).valid w :=
  ⟨small_valid f (Suffix.left w) (forward w),small_valid f (Suffix.right w) (backward w)⟩

end
end LocalPlan

theorem certificate_suffices (localBound : LocalPlan.Certificate)
    (walks : Physical LocalPlan.plans) : Target := by
  apply remaining_suffices
  exact ⟨LocalPlan.decisions,LocalPlan.timed,
    fun w _ => LocalPlan.valid (LocalPlan.check localBound) w,walks⟩

end CubicHP.Ratio
