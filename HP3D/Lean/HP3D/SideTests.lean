module

public import HP3D.FullClaim

/-! The three equal-height face tests and the two ways to choose a neighboring deletion. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Run

open Way
def regular (z : Scene) := anchor z ∨ double z
def anyTest (z : Scene) := regular z ∨ first z
def strong (z : Scene) := meet (other flat) anchor anyTest z ∨ meet (other flat) first regular z
def weak := meet (other flat) double anyTest
def carry (z : Scene) := weak z ∧ ¬erased z
def paidSide (z : Scene) := across flat z ∨ across tilt z
def highTest (z : Scene) :=
  meet (other high) anchor anchor z ∨ meet (other high) anchor first z ∨ meet (other high) first anchor z

theorem first_info : ∀ᶠ z in bulk, first z → erased z ∧ F z := by
  filter_upwards [safe_target] with z a h
  exact ⟨a h.1 h.2,h.1⟩

theorem double_info : ∀ᶠ z in bulk, double z → ¬F z ∧ ¬T (below.go z) ∧
    (erased z ∨ (erased (before.go z) ∧ erased (ahead.go z) ∧ ¬F (ahead.go z))) := by
  filter_upwards [late_no_head,ahead.via late_no_head,mid_iff,ahead_late,both_ways]
    with z n u m l b h
  have v := (signal_and ..).mp h.2
  exact ⟨n (m.mp h.1).1,(signal_not ..).mp v.2,(b h.1 v.1).imp_right fun p =>
    ⟨p.1,p.2,u (l h.1)⟩⟩

theorem exclusions : ∀ᶠ z in bulk, (anchor z → ¬double z) ∧ (regular z → ¬F z) := by
  filter_upwards [late_no_head,double_info] with z n d
  exact ⟨fun a b => (d b).2.1 a.2,fun a => a.elim (fun t => n t.1) (fun t => (d t).1)⟩

theorem regular_info : ∀ᶠ z in bulk, regular z →
    (erased z ∧ ¬F z) ∨ (erased (before.go z) ∧ erased (ahead.go z) ∧ ¬F (ahead.go z)) := by
  filter_upwards [anchored,double_info,exclusions] with z a d s h
  have b := s.2 h
  rcases h with p|p
  · exact .inl ⟨a p,b⟩
  exact (d p).2.2.imp_left fun v => ⟨v,b⟩

theorem any_info : ∀ᶠ z in bulk, anyTest z →
    erased z ∨ (erased (before.go z) ∧ erased (ahead.go z)) := by
  filter_upwards [regular_info,first_info] with z r f h
  rcases h with v|v
  · exact (r v).imp And.left fun t => ⟨t.1,t.2.1⟩
  exact .inl (f v).1

theorem tilt_eq : ∀ᶠ z in bulk,
    (other tilt).go z = ahead.go ((other flat).go z) := by
  filter_upwards [(other flat).combine ahead] with z d
  rw [d]; rfl

theorem advance_eq : ∀ᶠ z in bulk,
    (other flat).go (ahead.go z) = before.go ((other flat).go z) ∧
      (other tilt).go (ahead.go z) = (other flat).go z := by
  filter_upwards [ahead.combine (other flat),(other flat).combine before,
    ahead.combine (other tilt)] with z a b c
  rw [a,b,c]; exact ⟨rfl,rfl⟩

end Run
end Scene
end
end HP3D.Profile
