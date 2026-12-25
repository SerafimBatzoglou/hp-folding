module

public import HP3D.RevisedScore

/-! A pair that keeps both stations deleted retains its entire reserved credit. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

open Way Bond
namespace Revision
variable (p : Event) (k : Bond) (L : Limit)

def kept (z : Scene) := Fund.money (Endcap.remain z.fits (mask p z))
  (Endcap.moving z.fits (mask p z)) (z.i,(k.step.go z).i)

theorem kept_fixed : Fixed (kept p k) := by
  refine ⟨2,by norm_num,fun z => ?_⟩
  rw [kept,abs_of_nonneg (Fund.money_nonneg ..)]
  exact money_le ..

theorem same_fare (z : Scene) (a : ¬p z) (b : ¬p (k.step.go z)) :
    kept p k z = fare k.step z := by
  have e : ¬mask p z z.i := a
  have f : ¬mask p z (k.step.go z).i := b
  simp only [kept,fare,Fund.money,Endcap.remain,Endcap.moving,mem_filter,e,f,
    not_false_eq_true,and_true,Fund.capacity,Fund.relocated,Fund.spent]

theorem adequate : mean L (Bond.survive p k) ≤ mean L (kept p k) := by
  apply compare L (fixed_survive p k) (kept_fixed p k)
  filter_upwards [k.covered] with z h
  unfold Bond.survive gate
  split
  next e => rw [same_fare p k z e.1 e.2]; exact h
  exact Fund.money_nonneg ..

theorem share_total : mean L (share p) = total L (kept p) := by
  have a := kept_fixed p direct
  have b := kept_fixed p oblique
  have c := kept_fixed p (.opposite flat)
  have d := kept_fixed p (.opposite tilt)
  have e := kept_fixed p (.opposite high)
  rw [congr L (share_fixed p) (((a.add b).scale 2).add ((c.add d).add e)) (by
    filter_upwards [below_eq,slant_eq,other_eq flat,other_eq tilt,other_eq high] with z f g h i j
    simp only [share,Fund.share,kept,step,Move.go,f,g,h,i,j])]
  rw [add L ((a.add b).scale 2) ((c.add d).add e),scale L (a.add b),add L a b,
    add L (c.add d) e,add L c d]
  rfl

theorem pay : total L (Bond.survive p) ≤ mean L (share p) := by
  rw [share_total]
  unfold total
  linarith only [adequate p direct L,adequate p oblique L,adequate p (.opposite flat) L,
    adequate p (.opposite tilt) L,adequate p (.opposite high) L]

theorem consequence (v : valid p) :
    7 + 2*L.rate positive + Sample.neutral (Run.forcedPrice L.rate) +
      mean L remainder + mean L (savedCost p) ≤ 2*L.Q + 2*mean L (gate p load) := by
  linarith only [L.revision v,allowance L,pay p L,restore_loss L p]

end Revision

end Scene
end
end HP3D.Profile
