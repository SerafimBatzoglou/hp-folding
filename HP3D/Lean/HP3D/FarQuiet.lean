module

public import HP3D.FarReserve

/-! Ordinary loans and exchanges cannot occupy a free near slot facing a protected far column. -/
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

theorem still_mode : ∀ᶠ z in bulk, clear z → ∀ i, At z i → (lineAt z).mode i = Mode.stay := by
  filter_upwards [interior,mode_at] with z g d h i a
  rw [d i a,ite_eq_right _,ite_eq_right (small h)]
  intro v
  have hk := (index_ok g).1
  obtain ⟨l,b,_⟩ := Line.spare_info v.2.1
  apply h.1
  rw [sees,z.s.lookup_eq z.fits hk (inner_ok g).1 a.1 a.2,
    Profile.long,decide_eq_true_eq,← at_gap z.fits Release.quiet hk a.1,
    Scan.gap,List.getElem?_eq_getElem l,Option.getD_some]
  exact b

theorem vacant : ∀ᶠ z in bulk, clear z → ∀ i, At z i → ∀ t,
    ¬(lineAt z).abroad i 0 t ∧ ¬(lineAt z).abroad (i+1) (-1) t := by
  filter_upwards [still_mode,ahead.via no_previous,right_step,ahead_eq] with z d e u k h i g t
  have w := e (.inr h.2.1) (i+1) (u i g)
  simp only [lineAt,Move.go,k.1] at w
  refine ⟨fun a => a.1 (d h i g),?_⟩
  rintro ⟨_,⟨a,_⟩|⟨_,a|a⟩⟩
  · norm_num at a
  · exact w.1 a
  exact w.2 a.1

theorem guarded : ∀ᶠ z in bulk, T z → Exchange.guard z := by
  filter_upwards [Run.fresh_info] with z a h
  refine ⟨?_,fun d => ((a h).2 (Run.reserve d)).elim⟩
  rw [T,read_test,fresh,Bool.and_eq_true] at h
  rw [Exchange.Single,read_test]
  exact h.1

variable {q : Event} (v : Suitable q)
include v

theorem host : ∀ᶠ z in bulk, clear z → T (low z) → acts q (low z) (.one .one) := by
  filter_upwards [here,at_low,no_send v,below.via (no_send v),below.via guarded,
    below.via Exchange.single_job] with z a b d e g u h y j r
  obtain ⟨i,t⟩ := a
  have l := b i t j r
  have n : ¬Swap.accept z.s (swaps q z.fits) (low z).i.1 j := by
    rintro ⟨k,m,f,c,p⟩
    obtain ⟨rfl,rfl⟩ := Swap.inject (l.1.trans c.symm) (add_right_cancel (l.2.trans p.symm))
    exact d (small h) i t f
  change Swap.chart z.fits (swaps q z.fits) (low z).i.1 j = _
  have b' : ¬swaps q z.fits (low z).i.1 j := e (exposed (.inr y)) j r
  rw [Swap.chart,ite_eq_right b',ite_eq_right n]
  exact Swap.unchanged z.fits (by decide) (u (g y) j r.1 r.2)

theorem available : ∀ᶠ z in bulk, clear z → ∀ t, t ≠ center →
    (¬M (low z) ∨ (T (low z) ∧ t = top)) →
      Available z.s (jobs q z) z.i.1 (addr (low z),t) := by
  filter_upwards [vacant,no_send v,here,below.via here,below.via interior,below.via free_at,
    below.via fresh_home,at_low] with z b d a e g y f u h t n p
  obtain ⟨i,r⟩ := a
  obtain ⟨j,s⟩ := e
  have l := u i r j s
  have x := b h i r t
  have m : (lineAt (low z)).free j t := by
    rcases p with p|⟨p,rfl⟩
    · exact y (.inr p) j s t
    exact f p j s
  rw [← s.place]
  exact free_exterior (permits v.feasible z.fits) l (index_ok g).1 n (d (small h) i r)
    (fun _ _ c => unclaimed l n m x.1 x.2 c)


end Side
end Scene
end
end HP3D.Profile
