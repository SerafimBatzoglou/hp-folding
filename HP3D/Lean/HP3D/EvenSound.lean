module

public import HP3D.EvenMasks

/-! Turn each family of source, destination and guard masks into a certified endpoint. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace EvenRun
open Run Terminal Trade

theorem destination : ∀ᶠ z in bulk, ∀ c, sees (dest c) z →
    ((M z ∧ M (p z)) ∧ (c.1 = true → M (pp z) ∧ M (ppp z))) ∧
    Y z ∧ sees (fromTarget c.2.1) (initial c.1 z) ∧
    (c.2.2 = true → ¬M (next z)) ∧
    (c.1 = false → c.2.1 = .lifted → c.2.2 = false → ¬D (p z)) := by
  filter_upwards [span,shift,next_test,pre] with z a b d u c h
  have w {f : Test} (m : sees (restrictLift c f) z) :
      sees f z ∧ (c.1 = false → c.2.1 = .lifted → c.2.2 = false → ¬D (p z)) := by
    unfold restrictLift at m
    split at m
    · rw [signal_and,signal_not,u] at m
      exact ⟨m.1,fun _ _ _ => m.2⟩
    next g => exact ⟨m,fun x y v => (g ⟨x,y,v⟩).elim⟩
  obtain ⟨e,t⟩ := w (show sees (dest c) z from h)
  rw [signal_and,a,signal_and,signal_and,b] at e
  refine ⟨e.1,e.2.1,e.2.2.1,?_,t⟩
  intro m
  have y := e.2.2.2
  rw [endTest,ite_eq_left m,signal_and,signal_not,← d] at y
  exact y.2

theorem across : ∀ᶠ z in bulk, p (low z) = low (p z) ∧ pp (low z) = low (pp z) ∧
    ppp (low z) = low (ppp z) ∧ next (low z) = low (next z) := by
  filter_upwards [Isolated.back,before.via (before.via Run.backward)] with z d e
  refine ⟨d.1,d.2.1,?_,d.2.2⟩
  change p (pp (low z)) = _
  have w : pp (low z) = low (pp z) := d.2.1
  rw [w]
  exact e.symm

theorem begin_ok : ∀ᶠ z in bulk, ∀ k, D z → sees (fromSource k) z →
    sees (fromTarget k) (low z) → guard k z → onset k z := by
  filter_upwards [pre,below.via pre,across,first_iff] with z a b e f k d u v t
  cases k with
  | safe => exact ⟨u,v⟩
  | head => exact ⟨u,v,t.1 rfl⟩
  | free =>
    rw [fromSource,signal_not] at u
    rw [fromTarget,b,e.1,empty,signal_not] at v
    exact ⟨not_not.mp fun n => u (f.mpr ⟨d,n⟩),v⟩
  | bypassed =>
    rw [fromSource,a] at u
    rw [fromTarget,b,e.1] at v
    exact ⟨u,v⟩
  | lifted =>
    rw [fromSource,a] at u
    rw [fromTarget,b,e.1] at v
    exact ⟨u,v,t.2 rfl⟩

theorem sound : ∀ᶠ z in bulk, ∀ c ∈ codes, branch c z → Fits c z := by
  filter_upwards [source_info,below.via destination,across,before.via begin_ok,
    before.via (before.via (before.via begin_ok))] with z a b e y t c v h
  obtain ⟨⟨⟨d,f⟩,l⟩,m,n⟩ := a c h.1
  have r := b c h.2.1
  rw [e.1,e.2.1,e.2.2.1,e.2.2.2] at r
  obtain ⟨⟨⟨_,p'⟩,q⟩,w,g,o,u⟩ := r
  refine ⟨v,d,f,w,p',fun i => ⟨(l i).1,(l i).2,q i⟩,?_,n,o,u⟩
  have j := h.2.2
  unfold initial at g m j ⊢
  by_cases i : c.1 = true
  · rw [ite_eq_left i] at g m j ⊢
    rw [e.2.2.1] at g
    exact t _ (l i).2 m g j
  rw [ite_eq_right i] at g m j ⊢
  rw [e.1] at g
  exact y _ f m g j

end EvenRun
end Scene
end
end HP3D.Profile
