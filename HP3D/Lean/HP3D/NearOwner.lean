module

public import HP3D.FarQuiet

/-! Only an ordinary single can occupy the second side slot, even after every scheduled relay runs. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Side
open Way Bond Revision Extension

open Assembly Relay Trade EvenRun Tier

variable {q : Event} (v : Suitable q)
include v

theorem preserved {z : Scene} {l j : ℕ} {t : Token}
    (d : Available z.s (jobs q z) z.i.1 t)
    (n : ∀ k i, color z.i.1 = color k → ¬Relay.reserve (roles q z) z.s k i t)
    (g : l ≤ z.s.last) (c : color z.i.1 = color l) (b : j ≤ z.s.size l) :
    ¬(layout q z l j).has (pathAt z.s l j) t := by
  intro u
  have a := scheduled q z v
  obtain ⟨k,e,i,r,y,x,m,h,_⟩ := Relay.origin a.typed a.links g b u
  rcases List.mem_append.mp m with w|w
  · exact d.2 k e (c.trans y) i r ⟨x,w,h⟩
  exact n k i (c.trans y) ⟨x,w,h⟩

theorem resident : ∀ᶠ z in bulk, clear z → T (low z) →
    ∀ l ≤ z.s.last, color z.i.1 = color l → ∀ j ≤ z.s.size l,
    (layout q z l j).has (pathAt z.s l j) (addr (low z),Tier.base) →
      layout q z l j = .one .one ∧ pathAt z.s l j = addr (low z) := by
  filter_upwards [host v,below.via here,below.via interior,low_addr] with z f a g e h y l d c j b m
  obtain ⟨i,t⟩ := a
  have u := f h y i t
  have w : layout q z (low z).i.1 i = .one .one :=
    (unaltered q (low z) (single_kept q (low z) u)).trans u
  have x : (layout q z (low z).i.1 i).has (pathAt z.s (low z).i.1 i) (addr (low z),Tier.base) := by
    rw [w]
    refine ⟨(0,Tier.base),by decide,?_⟩
    change (pathAt z.s (low z).i.1 i+0,Tier.base) = _
    rw [add_zero]; exact congrArg (fun a => (a,Tier.base)) t.place
  obtain ⟨rfl,rfl⟩ := (scheduled q z v).legal.unique _ (index_ok g).1 l d (e.1.trans c)
    i t.1.le j b _ x m
  exact ⟨w,t.place⟩

theorem only : ∀ᶠ z in bulk, clear z → ¬M (low z) ∨ T (low z) →
    ∀ l ≤ z.s.last, color z.i.1 = color l → ∀ j ≤ z.s.size l, ∀ t, t ≠ center →
    (layout q z l j).has (pathAt z.s l j) (addr (low z),t) →
      T (low z) ∧ layout q z l j = .one .one ∧ pathAt z.s l j = addr (low z) ∧ t = Tier.base := by
  filter_upwards [available v,no_reserve q v,resident v] with z a e r h y l d c j b t n m
  have w : ¬(¬M (low z) ∨ (T (low z) ∧ t = top)) := fun x =>
    preserved v (a h t n x) (fun k i u => e h (exposed y) k i u t n) d c b m
  have s := y.resolve_left (fun p => w (.inl p))
  have o : t ≠ top := fun p => w (.inr ⟨s,p⟩)
  obtain rfl : t = Tier.base := by cases t <;> first | rfl | contradiction
  exact ⟨s,(r h s l d c j b m).1,(r h s l d c j b m).2,rfl⟩


end Side
end Scene
end
end HP3D.Profile
