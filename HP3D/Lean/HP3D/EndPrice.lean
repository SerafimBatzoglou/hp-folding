module

public import HP3D.EndPayment

/-! Seven additional joint events yield the exact ENDCAP price. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

theorem Split.left {p a b : Event} (h : Split p a b) (q : Event) :
    Split (restrict q p) (restrict q a) (restrict q b) := by
  filter_upwards [h] with z u
  simp only [restrict,u.1,and_or_left]
  exact ⟨trivial,fun v w => u.2 v.2 w.2⟩

namespace Terminal
open Run

theorem by_lift : Split access viaLift viaPass := by
  filter_upwards [access_cases] with z c
  exact ⟨Iff.rfl,c.1⟩

theorem by_owner : Split viaPass (fun z => donated false (below.go z))
    (fun z => donated true (below.go z)) := by
  filter_upwards [below.via in_room,below.via (donor_rule false),below.via (donor_rule true)]
    with z r a b
  simp only [Bool.false_eq_true,ite_false,ite_true] at a b
  simp only [viaPass,a,b]
  exact r

theorem by_fill : Split short (restrict N₁ access) (restrict N₁ viaFill) := by
  filter_upwards [access_cases] with z c
  simp only [short,restrict,and_or_left]
  exact ⟨trivial,fun a b => c.2 a.2 b.2⟩

variable (L : Limit) (a : Test)
theorem owner_rate (u : Bool) :
    prob L (restrict (sees a) (fun z => donated u (below.go z))) =
      Sample.neutral (tripleCost a (donorMask u) empty L.rate) := by
  rw [← triple_prob L 0 (if u then 1 else -1)]
  apply prob_iff
  filter_upwards [below.combine (atOwner u),(below.join (atOwner u)).combine below]
    with z h k
  simp only [restrict,donated,h,k]
  cases u <;> rfl

def accessPrice (f : Test) (r : Rates) (i : Bool) :=
  tripleCost f firstD emptyTwo r i + tripleCost f (donorMask false) empty r i +
    tripleCost f (donorMask true) empty r i

theorem access_rate : prob L (restrict (sees a) access) =
    Sample.neutral (accessPrice a L.rate) := by
  have e : restrict (sees a) viaLift =
      meet below (sees a) (meet below (sees firstD) (sees emptyTwo)) := rfl
  rw [(by_lift.left _).count L,(by_owner.left _).count L,e,vertical_three,owner_rate,owner_rate]
  unfold Sample.neutral accessPrice
  ring

def endPrice (r : Rates) (i : Bool) :=
  forcedPrice r i +
    5*(accessPrice n₁ r i + tripleCost n₁ Release.longStart Release.safePos r i) +
    9*accessPrice nL r i

theorem total : Sample.neutral (endPrice L.rate) =
    Sample.neutral (forcedPrice L.rate) + 5*prob L short + 9*prob L long := by
  have e : restrict N₁ viaFill =
      meet below (sees n₁) (meet below (sees Release.longStart) (sees Release.safePos)) := rfl
  have t : long = restrict (sees nL) access := rfl
  rw [by_fill.count L,e,vertical_three,t,N₁,access_rate,access_rate]
  unfold Sample.neutral endPrice
  ring

theorem endcap : 7/2 + L.rate positive + Sample.neutral (endPrice L.rate)/2 ≤ L.Q := by
  rw [total]
  linarith only [earned L]

end Terminal
end Scene
end
end HP3D.Profile
