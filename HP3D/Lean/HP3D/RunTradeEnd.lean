module

public import HP3D.RunTradeTests

/-! The three-run starts with a lift. The four-run has two pairs. Both leave the last position consumed. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Trade
open Run Terminal

theorem arrive : ∀ᶠ z in bulk, ¬F z → erased z → D (next z) → ¬D (next (next z)) →
    Y (low (next z)) → surplus (next z) := by
  filter_upwards [ahead.via at_safe,previous_next] with z e g n a d m y
  unfold prev next at g
  rw [g] at e
  exact e d m y a n

theorem trio_lift : ∀ᶠ z in bulk, trio z →
    ¬erased z ∧ D (low z) ∧ D (low (next z)) ∧ Y (low (next (next z))) := by
  filter_upwards [three_iff,below.via next_test,forward,ahead.via forward,
    ahead.via (below.via next_safe),causes,erase_iff] with z u n v w t c a h
  have m := h.2.1
  rw [Start,starting,signal_and,← n,← v] at m
  have e := t m.2
  rw [← w] at e
  have l : lift z := ⟨(u.mp h.1).1,m.1,h.2.2⟩
  exact ⟨fun p => (a.mp p).1.2 (c.mpr (.inr (.inl l))),(F_info m.1).1,m.2,e⟩

theorem trio_end : ∀ᶠ z in bulk, trio z → surplus (next (next z)) := by
  filter_upwards [three_iff,trio_lift,flip,ahead.via arrive,next_safe] with z u h t b a g
  obtain ⟨f,d,e,n⟩ := u.mp g.1
  obtain ⟨w,_,j,y⟩ := h g
  have p := (F_info f).1
  exact b (safe_iff.mp (a p)).2.1 ((t p d (reserve j)).mpr w) e n y

theorem four_end : ∀ᶠ z in bulk, quartet z → surplus (next (next (next z))) := by
  filter_upwards [four_iff,four_targets,safe_target,flip,ahead.via flip,ahead.via next_safe,
    ahead.via (ahead.via arrive)] with z u t h b a y l g
  obtain ⟨f,d,e,m,n⟩ := u.mp g.1
  obtain ⟨s,j,k,q⟩ := t.mp g.2
  have v := h f s
  have r := (a d e k).mpr (fun p => (b (F_info f).1 d j).mp p v)
  exact l (safe_iff.mp (y d)).2.1 r m n q

def endThree (z : Scene) := trio (prev (prev z))
def endFour (z : Scene) := quartet (prev (prev (prev z)))
def claimed (z : Scene) := endThree z ∨ endFour z

theorem enough : ∀ᶠ z in bulk, claimed z → surplus z := by
  filter_upwards [before.via (before.via trio_end),before.via (before.via (before.via four_end)),
    next_previous,before.via next_previous,before.via (before.via next_previous)]
    with z e f a b c h
  simp only [next,prev] at a b c e f
  rw [b,a] at e
  rw [c,b,a] at f
  exact h.elim e f

end Trade
end Scene
end
end HP3D.Profile
