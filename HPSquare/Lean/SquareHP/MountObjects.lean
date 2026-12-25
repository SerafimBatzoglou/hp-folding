module

public import SquareHP.TopPlan

/-! Westward placement by a half turn. The first square's east edge
    is exactly the right edge of the ideal object. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {i g : ℕ} {p : Site}

def topOrigin (i : ℕ) := P.rightX i - A.stock.rad (P.label i) 0 +
  (P.topPlan i).centerX 10 (A.start i)
def topMap (i : ℕ) := westbound (P.topOrigin i) (P.level i)
def topStart (i : ℕ) := (P.topPlan i).startRank 10 (A.start i)
def topEnd (i : ℕ) := (P.topPlan i).endRank 10 (finalGroup A i)
def topSites (i : ℕ) := imageRegions (P.topMap i) ((P.topPlan i).used 10 (P.topStart i) (P.topEnd i))
def topTable (i : ℕ) := imageTable (P.topMap i) (point ((P.topPlan i).timer 10))

theorem mounted (m : i ∈ A.objects) :
    Ribbon ((P.topPlan i).timer 10) (P.topTable i) (P.topStart i) (P.topEnd i) (P.topSites i) :=
  (P.top_ribbon m).toWest (P.topOrigin i) (P.level i)

def topRegion (i : ℕ) (p : Site) :=
  P.leftX i-A.s.slack ≤ p.1 ∧ p.1 ≤ P.rightX i+A.s.slack ∧
  P.floorY i-A.s.slack ≤ p.2 ∧ p.2 ≤ P.roofY i+A.s.slack

theorem positive_rad (m : i ∈ A.objects) (g : ℕ) :
    17*A.s.unitZ ≤ 2*A.stock.rad (P.label i) g :=
  (A.fixed.radius (Strip.Inventory.small_mem (P.label_obj m)) g).1

theorem top_extent (m : i ∈ A.objects) : Monotone (Strip.extent (A.stock.rad (P.label i))) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [Strip.extent_succ]
  have := P.positive_rad m j
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  omega

theorem object_edges (m : i ∈ A.objects) (b : g < A.stock.len i) :
    0 ≤ Strip.extent (A.stock.rad (P.label i)) g ∧
    P.leftX i + Strip.extent (A.stock.rad (P.label i)) g + 2*A.stock.rad (P.label i) g ≤
      P.rightX i := by
  have u := P.top_extent m (show 0 ≤ g by omega)
  rw [Strip.extent_zero] at u
  have w := P.top_extent m (show g+1 ≤ A.stock.len i from b)
  rw [Strip.extent_succ] at w
  rw [P.top_width m]
  exact ⟨u,by omega⟩

theorem top_excess (m : i ∈ A.objects) (b : g < A.stock.len i) :
    0 ≤ (g:ℤ)*A.s.extraStep ∧ (g:ℤ)*A.s.extraStep+2*A.s.wNat < A.s.slack := by
  have := A.catalog.valid (Strip.Inventory.small_mem m) b
  exact A.s.excess_bound (by omega)

theorem mount_square (m : i ∈ A.objects) (b : g < A.stock.len i)
    (hit : (P.topPlan i).groupBox 10 (A.start i+g) p) :
    P.topRegion i (P.topMap i p) := by
  obtain ⟨u,v⟩ := P.object_edges m b
  have e := top_excess m b
  have r := P.radius_cap m g
  unfold Size.Plan.groupBox at hit
  dsimp only at hit
  rw [P.top_rad m b,P.plan_size,P.top_center m b] at hit
  unfold topRegion topMap topOrigin westbound roofY level
  dsimp only
  omega

end SquareHP.Rails.Instance.Assignment
