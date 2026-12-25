module

public import SquareHP.OuterMarks

/-! The arrival and departure bundles need only certify their own
    boundary at the marked section. No port uniqueness on all sites
    of the marked boundary is presumed. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance)

theorem outer_join {j : ℕ} (h : j = 0 ∨ j = A.s.groups) (E : Finset ℕ)
    {a b : Ports} {x y : ℤ} {L R : Regions}
    (l : Bundle a (southPort x y) (fun _ => A.s.J.toNat) L)
    (d : Bundle (southPort x (y-A.markDrop)) b (fun _ => A.s.J.toNat) R)
    (top : ∀ r, r ≤ 4 → ∀ p, L r p → y < p.2 ∨ p = southPort x y r)
    (low : ∀ r, r ≤ 4 → ∀ p, R r p → p.2 < y-A.markDrop ∨ p = southPort x (y-A.markDrop) r)
    (f : Rack a) (g : Rack b) :
    ∃ S, Spelled (A.plan.timer 10) E (A.outerBefore j) (A.plan.startRank 10 j)
      a b (mergeSites (mergeSites L S) R) ∧
      ∀ r, r ≤ 4 → ∀ p, S r p → x-A.s.slack < p.1 ∧ p.1 < x+A.s.slack ∧
        y-A.markDrop ≤ p.2 ∧ p.2 ≤ y := by
  obtain ⟨S,w,q⟩ := A.outer_marks j (by omega) x y E
  have mono (r : ℕ) (_ : r ≤ 4) := (A.plan.timer_mono 10 r).monotone
  have u := w.paths mono
  have m : Touch L S (southPort x y) := by
    apply u.first_touch
    intro r i s k p b c
    exact (top r i p b).resolve_left (not_lt.mpr (q s k p c).2.2.2)
  have n : Touch S R (southPort x (y-A.markDrop)) := by
    apply u.last_touch
    intro r i s k p b c
    exact (low s k p c).resolve_left (not_lt.mpr (q r i p b).2.2.1)
  have t : Apart L R := by
    intro r i s k p b c
    have a₁ := top r i p b
    have a₂ := low s k p c
    have := A.short_drop
    simp only [southPort,Prod.ext_iff] at a₁ a₂
    omega
  have v := l.spell (c := A.plan.timer 10) (E := E) (A.outerBefore j)
    (fun r _ => (A.outer_ticks h r).1) f (south_rack _ _)
  have z := d.spell (c := A.plan.timer 10) (E := E) (A.plan.marksEnd 10 j)
    (fun r _ => (A.outer_ticks h r).2) (south_rack _ _) g
  exact ⟨S,(v.join w mono m).join z mono (n.prepend t),q⟩

theorem outside_fan {c : Costs} (h : A.Small c 10000) (x y : ℤ) :
    ∃ n S, Fall x y (y-A.s.unitZ) (A.s.lambdaZ/16) n S ∧
      ∀ r, r ≤ 4 → c r+n r = A.s.J.toNat := by
  obtain ⟨n,f,g,e⟩ := A.adjust_plain (A.small_short h)
  refine ⟨cost5 n,_,g.fall x y (s := A.s),?_⟩
  intro r i
  have u := e (index5 r)
  simp only [index5_val i] at u
  unfold cost5
  omega

end SquareHP.Rails.Instance
