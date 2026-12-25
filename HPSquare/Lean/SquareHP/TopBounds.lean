module

public import SquareHP.MountObjects

/-! Include the central portions of the westward paths, all connectors
    and every occupied point of each object in its enlarged rectangle. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw Size.Plan
variable {A : Instance} (P : A.Assignment) {i r : ℕ} {p : Site}

theorem top_last (m : i ∈ A.objects) : A.stock.len i-1 < A.stock.len i := by
  have := (A.catalog.length i (Strip.Inventory.small_mem m)).1
  omega

theorem top_span (m : i ∈ A.objects) :
    P.topOrigin i - (P.topPlan i).axisX 10 (P.topStart i) ≤ P.rightX i ∧
    P.leftX i-A.s.slack ≤ P.topOrigin i-(P.topPlan i).axisX 10 (P.topEnd i) := by
  have a := top_last m
  have b := P.top_valid m a
  have e := top_excess m a
  have v := (P.topPlan i).group_span mobileBlock b
    ((P.topPlan i).limits mobileBlock b).2.1 le_rfl
  rw [P.plan_size,P.top_center m a] at v
  have t := P.object_edges m a
  have u := P.positive_rad m 0
  have w := P.positive_rad m (A.stock.len i-1)
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  have := A.s.weight_margin
  unfold topOrigin topStart topEnd finalGroup
  change (_ - (P.topPlan i).centerX 10 (A.start i) ≤ _) ∧ _
  omega

theorem top_strip (m : i ∈ A.objects)
    (hit : (P.topPlan i).stripAt 10 (P.topStart i) (P.topEnd i) p) :
    P.topRegion i (P.topMap i p) := by
  have x := P.top_span m
  have y := (P.levels i).2.2.2.2.2
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  have := A.s.slack_lower
  have := A.s.big
  unfold stripAt shallow rise at hit
  rw [P.plan_size] at hit
  unfold topRegion topMap westbound roofY level
  dsimp only
  omega

theorem top_room (m : i ∈ A.objects) (hr : r ≤ 4) (hit : P.topSites i r p) :
    P.topRegion i p := by
  obtain ⟨q,h,rfl⟩ := hit
  have a := top_last m
  rcases (P.topPlan i).covers_interval (P.top_scaled i) mobileBlock
    (j := A.start i) (k := finalGroup A i) hr h with u|⟨g,b,c,t⟩
  · exact P.top_strip m u
  unfold finalGroup at c
  exact P.mount_square m (g := g-A.start i) (by omega) (by rwa [Nat.add_sub_of_le b])

end SquareHP.Rails.Instance.Assignment
