module

public import HP3D.EndPrice

/-! For a run of exactly two with two safe targets, charge the second gap. Its target excludes any restoration. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Terminal
open Run

def exactlyTwo := bothAt starting (negated (after (after missed)))
def bothSafe := bothAt Release.safePos (after Release.safePos)
def duet := meet below (sees exactlyTwo) (sees bothSafe)
def tail (z : Scene) := duet (before.go z)

theorem two_iff : ∀ᶠ z in bulk, sees exactlyTwo z ↔
    F z ∧ D (ahead.go z) ∧ ¬D (ahead.go (ahead.go z)) := by
  filter_upwards [next_test,ahead.via next_test] with z n u
  unfold exactlyTwo starting F D
  rw [signal_and,signal_and,signal_not,u,n,n,and_assoc]

theorem duet_iff : ∀ᶠ z in bulk, duet z ↔
    (F z ∧ D (ahead.go z) ∧ ¬D (ahead.go (ahead.go z))) ∧
    Y (below.go z) ∧ Y (below.go (ahead.go z)) := by
  filter_upwards [two_iff,below.via next_test,forward] with z t n w
  unfold duet meet bothSafe Y
  rw [t,signal_and,w,n]

theorem tail_info : ∀ᶠ z in bulk, tail z →
    D z ∧ ¬D (ahead.go z) ∧ Y (below.go z) ∧ ¬F z ∧ erased (before.go z) := by
  filter_upwards [before.via duet_iff,before.undo,before.via safe_target,first_iff]
    with z u v s f h
  change ahead.go (before.go z) = z at v
  rw [v] at u
  obtain ⟨⟨a,b,c⟩,g,t⟩ := u.mp h
  exact ⟨b,c,t,fun q => (f.mp q).2 (F_info a).1,s a g⟩

theorem safe_ineligible : ∀ᶠ z in bulk, Y (below.go z) → ¬payable z := by
  filter_upwards [below.via donation,zero_iff] with z d t h
  obtain ⟨p,f,_⟩ := safe_iff.mp h
  have v : ¬access z := fun w => w.elim (fun k => f k.1) (fun k => (d k).2.2 p)
  rintro ((⟨_,a|b⟩|⟨_,a⟩)|e)
  · exact v a
  · exact f (FL_info b.1).1
  · exact v a
  exact v (t.mp e).2.2.2

theorem tail_fund : ∀ᶠ z in bulk, tail z →
    ¬payable z ∧ ¬erased z ∧ remainder z = award z := by
  filter_upwards [tail_info,safe_ineligible,balance_at,erase_iff,blocked_iff,
    ahead.via blocked_iff] with z e p b g m t h
  obtain ⟨d,a,q,k,u⟩ := e h
  have v := m.mpr ⟨d,(wall_iff.mp (safe_wall q)).1⟩
  have l : ¬blocked (ahead.go z) := fun y => a (t.mp y).1
  have r : ¬canceled z := fun y => k (Release.head_info z.fits y).2.2.1
  exact ⟨p q,fun y => (g.mp y).2 u,by rw [b,ite_eq_left (And.intro v l),
    ite_eq_right r,ite_eq_left u]⟩

end Terminal
end Scene
end
end HP3D.Profile
