module

public import HP3D.RelayMode

/-! The start and interior of a valid chain retain their old one-gap jobs through all completed exchanges. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Assembly
open Relay Trade Run EvenRun Transfer Extension

theorem unpaired : ∀ᶠ z in bulk, ¬blocked (p z) → ∀ i, At z i → (lineAt z).used i = false := by
  filter_upwards [interior,before.via Exchange.not_used,before_eq] with z v d e b i h
  have t := d b
  simp only [Move.go,e.1,e.2] at t
  rw [← Bool.not_eq_true]
  cases i with
  | zero => exact Bool.false_ne_true
  | succ i =>
    intro g
    exact t ((Release.paired_before z.fits h.1 h.2).mpr
      ((Endcap.used z.fits (index_ok v).1 _).mp g).1)

theorem solo : ∀ᶠ z in bulk, D z → ¬M (low z) → ¬blocked (p z) →
    ∀ i, At z i → (lineAt z).job i = .one ((lineAt z).extra i) := by
  filter_upwards [interior,unpaired,blocked_iff,Exchange.no_denial] with z v a b e d m u i h
  have hk := (index_ok v).1
  have t := e (fun g => m (b.mp g).2) i h.1 h.2
  have k : ¬(lineAt z).deniedAt i := t
  have l : (lineAt z).n = z.s.size z.i.1 := sized z.fits (Endcap.policy z.fits) hk
  rw [D,sees,z.s.lookup_eq z.fits hk (inner_ok v).1 h.1 h.2,missed,Scan.miss,
    Bool.and_eq_true,decide_eq_true_eq] at d
  have y : 2 ≤ Scan.gap (lineAt z).a i := by
    rw [show Scan.gap (lineAt z).a i = _ from at_gap z.fits (Endcap.policy z.fits) hk h.1]
    exact d.1
  simp [Line.job,Line.single,a u i h,k,l,h.1.ne,show Scan.gap (lineAt z).a i ≠ 0 by omega,
    show Scan.gap (lineAt z).a i ≠ 1 by omega]

variable {q : Event} (v : Suitable q)
include v

theorem lift_job : ∀ᶠ z in bulk, liftable z → acts q z (.one .lift) := by
  filter_upwards [solo,requested,lift_order,first_iff,before.via blocked_iff]
    with z s e l f b h i g
  have a := f.mp h.1
  have u := s a.1 h.2.1 (fun w => a.2 (b.mp w).1) i g
  rw [Line.extra,e a.1 i g,l h] at u
  exact stays v (by decide) (by decide) u (by decide)

theorem away_job : ∀ᶠ z in bulk, transit z → acts q z (.one .away) := by
  filter_upwards [solo,requested,cross_order,late_iff,before.via blocked_iff,Run.backward]
    with z s e l f b t h i g
  have a := (f.mp h.1).1
  have d : ¬M (low (p z)) := by rw [show low (p z) = p (low z) from t]; exact h.2.2
  have u := s a h.2.1 (fun w => d (b.mp w).2) i g
  rw [Line.extra,e a i g,l h] at u
  exact stays v (by decide) (by decide) u (by decide)

end Assembly
end Scene
end
end HP3D.Profile
