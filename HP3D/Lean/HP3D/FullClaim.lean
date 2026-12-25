module

public import HP3D.HalfClaim

/-! The full-credit and half-credit claims use disjoint first endpoints. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Run

def fullTarget (z : Scene) :=
  (sees third z ∧ M (below.go z)) ∨ (sees second z ∧ T (below.go z))
def fullClaim := meet below F fullTarget
def primary (z : Scene) := within z ∧ F z

theorem full_info : ∀ᶠ z in bulk, fullTarget z →
    Y z ∧ ((erased z ∧ ¬F z) ∨
      (erased (before.go z) ∧ ¬F (before.go z) ∧ ¬S (before.go z))) := by
  filter_upwards [not_followed,previous_test,late_no_head,before.via late_no_head,
      alternate,anchored,late_long] with z y p h g e a l q
  rcases q with ⟨u,v⟩|⟨u,v⟩
  · rw [third,signal_and,← (show Late (before.go z) ↔ sees (previous trailing) z from p trailing)] at u
    refine ⟨y u.1,?_⟩
    by_cases t : erased z
    · exact .inl ⟨t,h u.1⟩
    exact .inr ⟨not_not.mp (mt (e u.1 v).mpr t),g u.2,l u.1⟩
  rw [second,signal_and] at u
  exact ⟨y u.1,.inl ⟨a ⟨u.1,v⟩,h u.1⟩⟩

theorem full_credit : ∀ᶠ z in bulk, fullClaim z → primary z := by
  filter_upwards [below.via full_info,safe_target,after_below] with z g f e h
  obtain ⟨y,l⟩ := g h.2
  have a := f h.1 y
  have k : fromRow z := .inl h.1
  refine ⟨?_,h.1⟩
  rcases l with ⟨b,c⟩|⟨b,c,d⟩
  · exact .inl ⟨k,a,b,fun u => c u.2⟩
  rw [e] at b c d
  exact .inr ⟨k,⟨a,b,fun u => c u.2⟩,d⟩

def sameBonus (L : Limit) := prob L halfClaim + 2*prob L fullClaim

theorem same_bound (L : Limit) : sameBonus L ≤ 2*(prob L upright + prob L skew) := by
  have e : Split within primary secondary := by
    filter_upwards with z
    by_cases h : F z <;> simp [primary,secondary,h]
  unfold sameBonus
  linarith only [prob_le L _ _ full_credit,half_bound L,e.count L,within_bound L]

end Run
end Scene
end
end HP3D.Profile
