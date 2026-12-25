module

public import SquareHP.MoveSpec

/-! The single schedule that will be used in both directions. No
    matching witness enters the word or any of its lengths. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Size
variable (A : Instance)

def plan : Plan where
  size := A.s
  scale := (A.s.unitZ/4-1).toNat
  frames := (A.stock.total/4).toNat
  radii j := (A.flat j/2).toNat
  moves j _ := (A.desired j/2-2).toNat

theorem scale_eq : (A.plan.Z:ℤ) = A.s.unitZ := by
  change ((4*((A.s.unitZ/4-1).toNat+1):ℕ):ℤ) = _
  have := A.s.unit_even
  have p : 0 < A.s.unitZ := A.fixed.scale.pos
  omega

theorem frames_eq : (A.plan.FZ:ℤ) = A.stock.total := by
  change ((4*(A.stock.total/4).toNat:ℕ):ℤ) = _
  have := A.frame_sum
  omega

theorem strip_eq : A.plan.QZ = A.stock.Q := by
  rw [Plan.QZ,A.scale_eq,A.frames_eq]
  rfl

theorem radius_eq {j : ℕ} (h : j < A.s.groups) : (A.plan.z 10 j:ℤ) = A.flat j := by
  change ((2*(A.flat j/2).toNat:ℕ):ℤ) = _
  have := A.flat_bounds h
  have p : 0 < A.s.unitZ := A.fixed.scale.pos
  omega

theorem movement_eq (j : ℕ) (b : Bool) : (A.plan.movement 10 j b:ℤ) = A.desired j :=
  (A.legal j).encode

theorem scaled : A.plan.Scaled := by
  constructor
  · rw [A.scale_eq]
    exact le_refl _
  intro j h
  have z := A.scale_eq
  have p := A.radius_eq h
  change ((2*A.plan.radii j:ℕ):ℤ) = A.flat j at p
  have := A.flat_bounds h
  have : 0 < A.s.unitZ := A.fixed.scale.pos
  omega

theorem large : A.plan.LargeRadii := by
  intro j h
  rw [A.scale_eq,A.radius_eq h]
  exact (A.flat_bounds h).1

theorem bounded : A.plan.FrameBound := by
  rw [Plan.FrameBound,A.frames_eq,A.scale_eq]
  exact A.frame_sum.2.1

theorem at_piece {i j : ℕ} (m : i ∈ A.stock.I) (h : j < A.stock.len i) :
    A.plan.pieceRadius A.start i j = A.stock.rad i j := by
  rw [Plan.pieceRadius,A.radius_eq (A.catalog.valid m h),A.flat_at h]

theorem printed : A.plan.Printed A.stock.I A.start A.stock.len := by
  refine ⟨A.catalog,?_⟩
  intro i m j h
  have a := A.movement_eq (A.start i+j+1) false
  have b := A.movement_eq (A.start i+j+1) true
  have c := A.radius_eq (A.catalog.valid m (j := j) (by omega))
  have d := A.radius_eq (A.catalog.valid m h)
  have t := A.internal_desired m h
  rw [← Nat.add_assoc] at d t
  unfold Plan.internal
  change A.plan.movement 10 _ false + A.plan.movement 10 _ true =
    A.plan.z 10 _ + A.plan.z 10 _ + 4*A.s.wNat
  omega

end SquareHP.Rails.Instance
