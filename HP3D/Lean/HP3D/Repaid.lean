module

public import HP3D.OrderedDebits

/-! Leave all streak-end payments available and aggregate the signed cost of lost edges. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

def remainder (z : Scene) := Patch.balance
  (z.s.blocked z.a z.r z.i.1 z.i.2)
  (z.s.blocked z.a z.r z.i.1 (later z.i.1 z.i.2)) (z.s.lookup oneNext z.a z.r z.i.1 z.i.2)
  (canceled z) (Release.lost z.fits z.i.1 (earlier z.i.1 z.i.2))

theorem remainder_ge (z : Scene) : 0 ≤ remainder z := balance_nonneg ..
theorem remainder_fixed : Fixed remainder := by
  have b (x y u : Bool) (c p : Prop) : Patch.balance x y u c p ≤ 9 := by
    cases u <;> unfold Patch.balance <;> split_ifs <;> norm_num [unitR]
  exact ⟨9,by norm_num,fun z => by rw [abs_of_nonneg (remainder_ge z)]; exact b ..⟩

def reward (p : Event) (z : Scene) := 9*flag p z + 5*flag (restrict p S) z
theorem reward_fixed (p : Event) : Fixed (reward p) :=
  ((Fixed.flag _).scale _).add ((Fixed.flag _).scale _)

theorem reward_eq (p : Event) (z : Scene) :
    reward p z = deduction (p z) (z.s.lookup oneNext z.a z.r z.i.1 z.i.2) := by
  unfold reward flag restrict S sees deduction unitR
  by_cases h : p z <;> simp [h]

theorem refund_eq : ∀ᶠ z in bulk,
    refund z = reward bypass z + reward change z + remainder z := by
  filter_upwards [interior,causes,revised] with z i c v
  have t (a : change z) : ¬bypass z := fun h => (wall_iff.mp (v a).2).2 h.2
  rw [refund,Release.rebate,ite_eq_left i,reward_eq,reward_eq]
  change deduction (canceled z) _ + remainder z = _
  congr 1
  by_cases e : change z
  · simp [deduction,c,e,t e]
  simp [deduction,c,e]

open Way
variable (L : Limit)

def gross (p : Event) := 9*prob L p + 5*prob L (restrict p S)
def debit (p : Event) := 2*(prob L (meet below.inverse p F) +
  prob L (meet below.inverse (restrict p S) F) + prob L (meet slant.inverse p F) +
  prob L (meet (other flat) p loose) + prob L (meet (other tilt) p loose) +
  prob L (meet (other high) p loose))
def net (p : Event) := gross L p - debit L p
def edgeBonus := 2*(prob L mainV + prob L extraV + prob L shortD + prob L longD) +
  prob L (meet (other flat) candidate candidate) +
  prob L (meet (other tilt) candidate candidate) +
  prob L (meet (other high) candidate candidate)

theorem edge_claim : edgeBonus L ≤ totalMeans L initial + debit L change + 2*prob L fill := by
  unfold totalMeans edgeBonus debit
  linarith only [vertical_bound L,diagonal_bound L,side_bound L flat,
    side_bound L tilt,side_bound L high]

theorem reward_mean (p : Event) : mean L (reward p) = gross L p := by
  unfold reward gross prob
  rw [add L ((Fixed.flag _).scale _) ((Fixed.flag _).scale _),
    scale L (Fixed.flag _) _,scale L (Fixed.flag _) _]

theorem refund_mean : mean L refund = gross L bypass + gross L change + mean L remainder := by
  have a := reward_fixed bypass
  have b := reward_fixed change
  rw [congr L refund_fixed ((a.add b).add remainder_fixed) refund_eq,
    add L (a.add b) remainder_fixed,add L a b,reward_mean,reward_mean]

theorem account : 7 + 2*L.rate positive + edgeBonus L + gross L bypass +
    net L change - 2*prob L fill + mean L remainder + totalMeans L laterPay ≤
      2*L.Q + Sample.neutral (pairPrice L.rate) := by
  unfold net
  linarith only [L.patched,edge_claim L,refund_mean L,allocation L]

end Scene
end
end HP3D.Profile
