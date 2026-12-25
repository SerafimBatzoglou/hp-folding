module

public import HP3D.SideCarry

/-! The claims on the other face fit the remaining directions after averaging both face orders. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Run

open Way
variable (L : Limit)

theorem lower_side : 2*prob L strong + prob L weak ≤
    2*(prob L (across flat) + prob L (across tilt)) := by
  have s : Split weak direct carry := by
    filter_upwards with z
    by_cases h : erased z <;> simp [direct,carry,h]
  have a := Fixed.flag strong
  have b := Fixed.flag direct
  have c := Fixed.flag carry
  have g := Fixed.flag paidSide
  have u := compare L (((a.scale 2).add b).add (before.fixed c)) (g.scale 2) safe_budget
  rw [add L ((a.scale 2).add b) (before.fixed c),before.preserve L c (flag_ge carry),
    add L (a.scale 2) b,scale L a,scale L g] at u
  have e := Fixed.flag (across flat)
  have f := Fixed.flag (across tilt)
  have k := compare L g (e.add f) (by
    filter_upwards with z
    by_cases p : across flat z <;> by_cases q : across tilt z <;>
      norm_num [flag,paidSide,p,q])
  rw [add L e f] at k
  rw [s.count L]
  unfold prob
  linarith only [u,k]

theorem high_ready : ∀ᶠ z in bulk, anchor z → erased z ∧ ¬F z ∧ T (below.go z) := by
  filter_upwards [anchored,exclusions] with z d g p
  exact ⟨d p,g.2 (.inl p),p.2⟩

theorem high_pay : prob L highTest ≤ prob L (across high) := by
  apply prob_le
  filter_upwards [high_ready,(other high).via high_ready,first_info,(other high).via first_info]
    with z u v a b h
  rcases h with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · exact ⟨⟨(u p).1,(v q).1,fun m => (u p).2.1 m.1⟩,
      fun _ => ⟨.inr (u p).2.2,.inr (v q).2.2⟩⟩
  · exact ⟨⟨(u p).1,(b q).1,fun m => (u p).2.1 m.1⟩,
      fun _ => ⟨.inr (u p).2.2,.inl (b q).2⟩⟩
  exact ⟨⟨(a p).1,(v q).1,fun m => (v q).2.1 m.2⟩,
    fun _ => ⟨.inl (a p).2,.inr (v q).2.2⟩⟩

def sideBonus := prob L strong + prob L weak / 2 + prob L highTest
def additional := 2*(prob L upright + prob L skew) +
  prob L (across flat) + prob L (across tilt) + prob L (across high)

theorem covered : sameBonus L + sideBonus L ≤ additional L := by
  unfold sideBonus additional
  linarith only [same_bound L,lower_side L,high_pay L]

theorem enough : additional L ≤ totalMeans L laterPay := by
  unfold additional totalMeans
  linarith only [vertical L,diagonal L,side L flat,side L tilt,side L high]

theorem score : 7 + 2*L.rate positive + Sample.neutral (repairPrice L.rate) +
    mean L remainder + sameBonus L + sideBonus L ≤ 2*L.Q := by
  linarith only [covered L,enough L,price_bound L]

end Run
end Scene
end
end HP3D.Profile
