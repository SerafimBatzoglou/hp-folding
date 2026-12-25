module

public import HP3D.TwoFaces

/-! Conditional value of a cancellation on three rows, including the charge for each lost edge. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

/-- The single-partner source test A is the intersection of a and S. -/
def netPrice (a A b c : Test) (r : Rates) (i : Bool) :=
  let p := tripleCost a b c r i
  let q := tripleCost A b c r i
  9*p + 5*q - 2*((2*p+q)*freq r (!i) firstD +
    p*(2*pairCost firstD reserved r i + pairCost firstD reserved r (!i)))

variable (L : Limit) (x y : ℤ) (a A b c : Test)

theorem net_congr (p q : Event) (e : ∀ᶠ z in bulk, p z ↔ q z) : net L p = net L q := by
  have u : ∀ᶠ z in bulk, restrict p S z ↔ restrict q S z := by
    filter_upwards [e] with z w; simp only [restrict,w]
  have j (m : Move) (a : Event) : prob L (meet m p a) = prob L (meet m q a) := by
    apply prob_iff
    filter_upwards [e] with z w; simp only [meet,w]
  have t : prob L (meet below.inverse (restrict p S) F) =
      prob L (meet below.inverse (restrict q S) F) := by
    apply prob_iff
    filter_upwards [u] with z w; simp only [meet,w]
  unfold net gross debit
  simp only [prob_iff L _ _ e,prob_iff L _ _ u,j,t]

open Way
theorem triple_net (u : bothAt a oneNext = A) :
    net L (triple x y a b c) = Sample.neutral (netPrice a A b c L.rate) := by
  have j : restrict (triple x y a b c) S = triple x y A b c := by
    rw [← u]
    exact funext fun z => propext (restricted x y a b c z)
  have e : below.inverse = same (-1) 0 := rfl
  have f : slant.inverse = same (-1) 1 := rfl
  have g : loose = meet below (sees firstD) (sees reserved) := rfl
  unfold net gross debit
  rw [j,e,f,g,F,triple_prob,triple_prob,upstream_prob,upstream_prob,upstream_prob,
    far_triple,far_triple,far_triple]
  simp only [netPrice,Sample.neutral,switch,show flat ≠ high by decide,
    show tilt ≠ high by decide,ite_false,ite_true,Bool.not_true,Bool.not_false]
  ring

theorem lift_rate : net L lift = Sample.neutral
    (netPrice firstD (lead true) firstD emptyTwo L.rate) := by
  have e : ∀ᶠ z in bulk, lift z ↔ triple 0 0 firstD firstD emptyTwo z := by
    filter_upwards [below.combine below] with z h
    unfold lift
    rw [h]; rfl
  exact net_congr L _ _ e |>.trans (triple_net L 0 0 _ _ _ _ rfl)

theorem hand_rate (u : Bool) : net L (hand u) = Sample.neutral
    (netPrice firstD (lead true) (donorMask u) empty L.rate) := by
  let y := if u then (1:ℤ) else -1
  have e : ∀ᶠ z in bulk, hand u z ↔ triple 0 y firstD (donorMask u) empty z := by
    filter_upwards [below.combine (atOwner u),(below.join (atOwner u)).combine below]
      with z h k
    unfold hand donated
    rw [h,k]
    cases u <;> rfl
  exact net_congr L _ _ e |>.trans (triple_net L 0 y _ _ _ _ rfl)

theorem fill_price :
    net L fill - 2*prob L fill = Sample.neutral (fun i =>
      netPrice (lead true) (lead true) Release.longStart Release.safePos L.rate i -
        2*tripleCost (lead true) Release.longStart Release.safePos L.rate i) := by
  have e : ∀ᶠ z in bulk, fill z ↔ triple 0 0 (lead true) Release.longStart Release.safePos z := by
    filter_upwards [below.combine below] with z h
    unfold fill
    rw [h]; rfl
  have u : bothAt (lead true) oneNext = lead true := by
    funext a i; simp [lead,bothAt]
  rw [net_congr L _ _ e,prob_iff L _ _ e,triple_net L _ _ _ _ _ _ u,triple_prob]
  unfold Sample.neutral
  ring

end Scene
end
end HP3D.Profile
