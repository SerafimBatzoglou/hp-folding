module

public import HP3D.ShiftQueries

/-! The four summands for each prefix and partner, in ordered units, with no competing codes at any endpoint. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Bypass
open Run Terminal Trade EvenRun Extension Transfer Way

def payment (v : Event) (z : Scene) :=
  6*flag v z + 2*(flag (restrict v Bond.vacantUp) z +
    flag (restrict v Bond.vacantSide) z + flag (restrict v Bond.vacantHigh) z)

theorem fixed (v : Event) : Fixed (payment v) :=
  ((Fixed.flag v).scale 6).add ((((Fixed.flag _).add (Fixed.flag _)).add (Fixed.flag _)).scale 2)

theorem pay_on {v : Event} {z : Scene} (h : v z) : payment v z = 2*(3+Bond.absent z) := by
  simp only [payment,Bond.absent,flag,restrict,h,true_and,ite_true]
  ring

theorem pay_off {v : Event} {z : Scene} (h : ¬v z) : payment v z = 0 := by
  simp [payment,flag,restrict,h]

def part (c : Code) (r : Rates) (i : Bool) := 6*base c r i + 2*(weight3 c (upperMask c.1) r i +
  base c r i * freq r i twoFree + base c r i * freq r (!i) Exchange.clear)
def total (r : Rates) (i : Bool) := ∑ c ∈ codes, part c r i

variable (L : Limit)
theorem pay_mean (v : Event) : mean L (payment v) =
    6*prob L v + 2*(prob L (restrict v Bond.vacantUp) + prob L (restrict v Bond.vacantSide)
      + prob L (restrict v Bond.vacantHigh)) := by
  have a := Fixed.flag (restrict v Bond.vacantUp)
  have b := Fixed.flag (restrict v Bond.vacantSide)
  have d := Fixed.flag (restrict v Bond.vacantHigh)
  unfold payment
  rw [add L ((Fixed.flag v).scale 6) ((((a.add b).add d)).scale 2),
    scale L (Fixed.flag v),scale L ((a.add b).add d),add L (a.add b) d,add L a b]
  rfl

theorem code_mean (c : Code) : mean L (payment (opportunity c)) =
    Sample.neutral (part c L.rate) := by
  have u : prob L (restrict (opportunity c) Bond.vacantUp) =
      Sample.neutral (weight3 c (upperMask c.1) L.rate) :=
    (prob_iff L _ _ (top_read.mono fun _ h => h c)).trans (three L c _)
  have b : prob L (restrict (opportunity c) Bond.vacantSide) =
      Sample.neutral (fun i => base c L.rate i * freq L.rate i twoFree) := by
    refine (prob_iff L _ _ ?_).trans (four L c flat twoFree)
    filter_upwards [side_read] with z e
    exact and_congr_right fun _ => e
  have f : prob L (restrict (opportunity c) Bond.vacantHigh) =
      Sample.neutral (fun i => base c L.rate i * freq L.rate (!i) Exchange.clear) := by
    refine (prob_iff L _ _ ?_).trans (four L c high Exchange.clear)
    exact Eventually.of_forall fun z => and_congr_right fun _ => high_read z
  have g : prob L (opportunity c) = Sample.neutral (base c L.rate) := three L c _
  rw [pay_mean,g,u,b,f]
  unfold Sample.neutral part
  ring

theorem conditioned (v : Event) : prob L (restrict event v) =
    ∑ c ∈ codes, prob L (restrict (opportunity c) v) := by
  rw [← family_prob L codes (fun c => restrict (opportunity c) v) key
    (index.mono fun _ a c h p => a c h p.1)]
  apply prob_iff
  filter_upwards with z
  simp only [family,event,restrict]
  exact ⟨fun ⟨⟨c,h,p⟩,q⟩ => ⟨c,h,p,q⟩,fun ⟨c,h,p,q⟩ => ⟨⟨c,h,p⟩,q⟩⟩

theorem total_mean : mean L (payment event) = Sample.neutral (total L.rate) := by
  rw [show Sample.neutral (total L.rate) = _ from product_sum codes (fun c => part c L.rate)]
  simp_rw [← code_mean,pay_mean]
  rw [conditioned,conditioned,conditioned,event,family_prob L codes opportunity key index]
  simp only [sum_add_distrib,← mul_sum]

end Bypass
end Scene
end
end HP3D.Profile
