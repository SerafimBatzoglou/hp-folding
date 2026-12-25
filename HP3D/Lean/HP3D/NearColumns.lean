module

public import HP3D.NearCenter

/-! Transport the two tests from far coordinates to the source pair and verify the local side rule. -/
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

def occupiedBy (q : Event) (z : Scene) :=
  ∀ l ≤ z.s.last, color z.i.1 = color l → ∀ j ≤ z.s.size l, ∀ t, t ≠ center →
    (layout q z l j).has (pathAt z.s l j) (addr z,t) →
      T z ∧ layout q z l j = .one .one ∧ pathAt z.s l j = addr z ∧ t = Tier.base

theorem room : ∀ᶠ z in bulk, ∀ i, At z i → ∀ t, Flank.nearRay z.s z.i.1 i t →
    Allowed z.s z.i.1 t := by
  filter_upwards [up_addr,below.inverse.via interior] with z b e i a t d
  have m : t.1.2 = (addr (above z)).2 := by
    rcases d.2 with w|w <;> rw [w,a.place,b.2]; rfl
  rw [Allowed,ite_eq_right d.1,m,← b.1]
  simp only [addr,axis_twice]
  exact z.s.good_level (index_ok e).1

variable {q : Event} (v : Suitable q)
include v

theorem occupant : ∀ᶠ z in bulk, clear (above z) → ¬M z ∨ T z → occupiedBy q z := by
  filter_upwards [below.inverse.via (only v),down_up,up_addr] with z a b d h y
  have e := a h
  change (¬M (low (above z)) ∨ T (low (above z))) → ∀ l ≤ z.s.last,
    color (above z).i.1 = color l → ∀ j ≤ z.s.size l, ∀ t, t ≠ center →
    (layout q z l j).has (pathAt z.s l j) (addr (low (above z)),t) →
      T (low (above z)) ∧ layout q z l j = .one .one ∧ pathAt z.s l j = addr (low (above z)) ∧
        t = Tier.base at e
  rw [b,d.1] at e
  exact e y

theorem column : ∀ᶠ z in bulk, slots z → ∀ i, At z i →
    ∀ l ≤ z.s.last, color z.i.1 = color l → ∀ j ≤ z.s.size l, ∀ t,
      Flank.nearRay z.s z.i.1 i t → (layout q z l j).has (pathAt z.s l j) t →
        layout q z l j = .one .one ∧ pathAt z.s l j = pathAt z.s z.i.1 i+(1,-1) ∧
          t = (pathAt z.s l j,Tier.base) := by
  filter_upwards [below.inverse.via (occupant v),below.inverse.via (ahead.via (occupant v)),
    up_addr,below.inverse.via right_addr] with z x y e r h i a l d c j b ⟨w,t⟩ n m
  obtain ⟨g,u|u⟩ := n
  · change w = _ at u
    rw [u,a.place,← e.2] at m
    have p := x h.2.1 (.inl h.1) l d (e.1.trans c) j b t g m
    exact (h.1 (Release.fresh_reserved p.1)).elim
  change w = _ at u
  change (next (above z)).i.1 = (above z).i.1 ∧
    addr (next (above z)) = addr (above z)+(1,0) at r
  have f : addr (next (above z)) = pathAt z.s z.i.1 i+(1,-1) := by
    rw [r.2,e.2,a.place,add_assoc,show ((0,-1):Pos)+(1,0) = (1,-1) by decide]
  rw [u,← f] at m
  have k := (congrArg color r.1).trans (e.1.trans c)
  obtain ⟨_,p,o,t'⟩ := y h.2.2.2 h.2.2.1 l d k j b t g m
  exact ⟨p,o.trans f,Prod.ext (u.trans (o.trans f).symm) t'⟩

theorem ready : ∀ᶠ z in bulk, candidateAt q z → Flank.Ready z.fits (layout q z) z.i := by
  filter_upwards [here,place,lost_iff,neighbors,room,column v,bare v,Assembly.pair v]
    with z a b c d e f g m h
  obtain ⟨i,y⟩ := a
  refine ⟨b,c.mpr h.1.1,d h.2.2,i,y.2,(index_ok b.inner).1,y.1,?_,?_,
    e i y,f h.2.2 i y,g h i y⟩
  · rw [y.2]; exact (inner_ok b.inner).1
  have w := (m h.1).1 i y
  rw [unaltered q z (pair_kept q z y h.2.1 w),w]
  split <;> simp


end Side
end Scene
end
end HP3D.Profile
