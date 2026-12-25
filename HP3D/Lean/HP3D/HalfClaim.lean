module

public import HP3D.RunEdges

/-! A half-credit test always finds a same-face edge rooted here or one scan step later. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Run

def halfTarget (z : Scene) :=
  (Mid z ∧ sees either (below.go z)) ∨ (Start z ∧ Y (below.go z))
def halfClaim := meet below Mid halfTarget
def secondary (z : Scene) := within z ∧ ¬F z

theorem half_info : ∀ᶠ z in bulk, halfTarget z →
    (D z ∧ D (ahead.go z)) ∧ ¬S z ∧
    (erased z ∨ (erased (before.go z) ∧ erased (ahead.go z) ∧ ¬S (before.go z))) := by
  filter_upwards [mid_iff,late_iff,late_long,if_either,next_test,safe_target,long_partner]
    with z m l g e n s u h
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨p,q⟩ := m.mp a
    refine ⟨⟨(l.mp p).1,q⟩,u q,?_⟩
    exact (e a b).imp_right fun t => ⟨t.1,t.2,g p⟩
  rw [Start,starting,signal_and,← n] at a
  exact ⟨⟨(F_info a.1).1,a.2⟩,u a.2,.inl (s a.1 b)⟩

theorem target_later : ∀ᶠ z in bulk,
    halfTarget (below.go z) → Late (below.go (ahead.go z)) := by
  filter_upwards [forward,below.via half_info,below.via advance] with z f k a h
  rw [f]
  exact a (k h).1.1 (k h).1.2

theorem left_credit : ∀ᶠ z in bulk, halfClaim z → erased z → secondary z := by
  filter_upwards [mid_iff,late_no_head,below.via half_info,after_below]
    with z m n g e h a
  obtain ⟨p,q⟩ := m.mp h.1
  have t := n p
  have k : fromRow z := .inr (.inl q)
  refine ⟨?_,t⟩
  rcases (g h.2).2.2 with b | ⟨b,_,v⟩
  · exact .inl ⟨k,a,b,fun y => t y.1⟩
  rw [e] at b v
  exact .inr ⟨k,⟨a,b,fun y => t y.1⟩,v⟩

theorem right_credit : ∀ᶠ z in bulk,
    halfClaim z → ¬erased z → secondary (ahead.go z) := by
  filter_upwards [both_ways,ahead_late,ahead.via late_no_head,target_later,
    below.via half_info,below.via twin,forward,ahead.via after_below,below.via ahead.undo]
    with z u g n l h v f e w r y
  have b := h r.2
  have a := ((u r.1 (v.mpr ⟨reserve b.1.1,reserve b.1.2⟩)).resolve_left y).2
  have t := n (g r.1)
  have k : fromRow (ahead.go z) := .inr (.inr (l r.2))
  refine ⟨?_,t⟩
  rcases b.2.2 with d | ⟨_,d,_⟩
  · have p : slant.go (ahead.go z) = below.go z := by rw [← e,f]; exact w
    exact .inr ⟨k,⟨a,p.symm ▸ d,fun j => t j.1⟩,by rw [p]; exact b.2.1⟩
  rw [← f] at d
  exact .inl ⟨k,a,d,fun j => t j.1⟩

theorem half_bound (L : Limit) : prob L halfClaim ≤ 2*prob L secondary := by
  have r := Fixed.flag secondary
  have b := compare L (Fixed.flag halfClaim) (r.add (ahead.fixed r)) (by
    filter_upwards [left_credit,right_credit] with z p q
    by_cases h : halfClaim z
    · rw [flag_on h]
      by_cases w : erased z
      · rw [flag_on (p h w)]; exact le_add_of_nonneg_right (flag_ge ..)
      rw [flag_on (q h w)]; exact le_add_of_nonneg_left (flag_ge ..)
    rw [flag_off h]; exact add_nonneg (flag_ge ..) (flag_ge ..))
  rw [add L r (ahead.fixed r),ahead.preserve L r (flag_ge _)] at b
  rw [two_mul]
  exact b

end Run
end Scene
end
end HP3D.Profile
