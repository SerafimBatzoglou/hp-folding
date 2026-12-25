module

public import HP3D.ShiftPermit

/-! All physical obligations for transfers and shifted bypasses. Only surviving exchanges receive an edge payment. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Assembly
open Relay Trade Run EvenRun Transfer Extension

def Compatible (q : Event) := ∀ z, q z → Bypass.remaining z
theorem Compatible.suitable {q : Event} (v : Compatible q) : Suitable q :=
  fun z h => (v z h).1

theorem shift {q : Event} (v : Compatible q) :
    ∀ᶠ z in bulk, Bypass.event z → feasible q z := by
  have s := v.suitable
  filter_upwards [Bypass.allowed,Bypass.decode,slide_one s,slide_two s,complete q,supply s,
    continue_at q,pair s,ahead.via (resume q),single_after]
    with z a b c d e f t r u l g
  have o := a g
  have h : intact q z := ⟨o.2.2.2,o.1.1,fun m => (v z m).2 g⟩
  have w := u (r h).2
  obtain ⟨i,m,y⟩ := g
  have j := b i m y
  have x := t (f _ j)
  cases k : i.2
  · exact e .slideSingle .resumeSingle (.inl ⟨.inr rfl,rfl⟩)
      (x _ (.inr (.inr (.inl rfl))) (c h _ j k)) (w.1 (l.mp (j.short k)))
  exact e .slideLong .resumeLong (.inr ⟨rfl,rfl⟩)
    (x _ (.inr (.inr (.inr rfl))) (d h _ j k)) (w.2 (j.longer k).1)

theorem realize {q : Event} (v : Compatible q) :
    ∀ᶠ z in bulk, Bypass.changed z → feasible q z := by
  filter_upwards [transfer v.suitable,shift v] with z a b h
  exact h.elim a b

theorem joint (L : Limit) :
    7/2 + L.rate positive + Sample.neutral (Bypass.price L.rate)/2 + prob L Bypass.event ≤ L.Q := by
  have v : Compatible Bypass.remaining := fun _ h => h
  exact bound L v.suitable.feasible (Eventually.of_forall fun _ => Iff.rfl) (realize v)

end Assembly
end Scene
end
end HP3D.Profile
