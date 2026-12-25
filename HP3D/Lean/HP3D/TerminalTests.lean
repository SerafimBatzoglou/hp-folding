module

public import HP3D.Surviving

/-! The endcap tests on a stationary sheet, including a head already canceled and a consumed tail. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Terminal
open Run

def n₁ := bothAt trailing oneNext
def nL := bothAt (bothAt missed (fun a i => decide (2 ≤ Scan.gap a (i+1))))
    (negated (after missed))

abbrev N₁ := sees n₁
abbrev NL := sees nL
def viaLift (z : Scene) := F (below.go z) ∧ sees emptyTwo (below.go (below.go z))
def viaPass (z : Scene) := donate (below.go z)
def viaFill (z : Scene) := FL (below.go z) ∧ Y (below.go (below.go z))
def access (z : Scene) := viaLift z ∨ viaPass z
def short (z : Scene) := N₁ z ∧ (access z ∨ viaFill z)
def long (z : Scene) := NL z ∧ access z
def qualifies (z : Scene) := short z ∨ long z
def restored (z : Scene) := Endcap.back z.fits z.i

theorem valid : Revision.valid restored := fun _ _ _ h => Endcap.support h

theorem access_info : ∀ᶠ z in bulk, access z ∨ viaFill z →
    B (below.go z) ∧ ¬Late (below.go z) := by
  filter_upwards [below.via donation,below.via late_no_head,below.via late_iff] with z e g v h
  have f (d : F (below.go z)) := And.intro (F_info d).2.1 (fun t => g t d)
  rcases h with (a|b)|p
  · exact f a.1
  · obtain ⟨r,_,n⟩ := e b
    refine ⟨r,fun l => n ?_⟩
    have u := (read_test (below.go z) missed).mp (v.mp l).1
    rw [missed,Scan.miss,Bool.and_eq_true,decide_eq_true_eq] at u
    rw [read_test,positive,decide_eq_true_eq]; omega
  exact f (FL_info p.1).1

theorem access_cases : ∀ᶠ z in bulk, (viaLift z → ¬viaPass z) ∧ (access z → ¬viaFill z) := by
  filter_upwards [below.via donation,below.via (below.via empty_iff)] with z d e
  have w := fun (a : viaLift z) (b : viaPass z) => (d b).2.1 a.1
  refine ⟨w,?_⟩
  rintro (a|a) b
  · exact (e.mp a.2).1 (wall_iff.mp (safe_wall b.2)).1
  exact (d a).2.1 (FL_info b.1).1

theorem short_iff : ∀ᶠ z in bulk, N₁ z ↔ D z ∧ ¬F z ∧ S z := by
  filter_upwards [late_iff,first_iff] with z a f
  unfold Late at a
  rw [N₁,n₁,signal_and,a,f]
  unfold S; tauto

theorem long_iff : ∀ᶠ z in bulk, NL z ↔ D z ∧ ¬S z ∧ ¬D (ahead.go z) := by
  filter_upwards [next_test] with z t
  rw [NL,nL,signal_and,signal_not,signal_and,← t]
  have q : D z → (sees (fun a i => decide (2 ≤ Scan.gap a (i+1))) z ↔ ¬S z) := by
    intro d
    have b := next_positive ((read_test _ _).mp d)
    rw [S,read_test,read_test,oneNext,decide_eq_true_eq]
    simp only [decide_eq_true_eq]
    omega
  by_cases d : D z
  · simp only [q d,← show D z = sees missed z from rfl,d,true_and]
  unfold D at *
  simp [d]

end Terminal
end Scene
end
end HP3D.Profile
