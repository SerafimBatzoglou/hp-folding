module

public import SquareHP.Sweep

/-! Bounds in physical units. The whole sum of dip depths is charged
    at most once per object per sweep, irrespective of permutation. -/
@[expose] public section
namespace SquareHP.Rails.Instance
variable (A : Instance)

theorem object_count : A.objects.card = A.s.objectCount := by
  have e : A.objects = Finset.Ico A.s.m (A.s.m+A.s.objectCount) := by
    ext i
    rw [A.object_iff,Finset.mem_Ico]
  rw [e,Nat.card_Ico]
  omega

def gateL := 600*A.s.unitZ
def gateR := A.stock.total+1000*A.s.unitZ

theorem gates : A.gateL < A.gateR ∧ A.gateL%2 = 0 ∧ A.gateR%2 = 0 := by
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  have := A.frame_sum
  unfold gateL gateR
  omega

namespace Assignment
variable {A} (P : A.Assignment) {i t : ℕ} {x z : ℤ}

theorem gate_room (m : i ∈ A.objects) :
    A.gateL+200*A.s.unitZ < P.colL i ∧ P.colR i+199*A.s.unitZ < A.gateR := by
  have f := P.host_frame m
  have b := P.berth_bounds m
  have l := P.inset_ok m
  have := A.s.slack_gap
  have := A.frame_stop f
  have := A.frame_limits f
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  unfold colL colR leftX rightX gateL gateR
  omega

theorem drop_bound (i : ℕ) : (P.dropBy i:ℤ) ≤ 26*A.s.unitZ := by
  have := P.levels i
  have := A.s.slack_gap
  have zpos : 0 < A.s.unitZ := A.fixed.scale.pos
  unfold dropBy
  omega

theorem depth_sum (t : ℕ) (x z : ℤ) :
    ((∑ i ∈ P.dips t x z, P.dropBy i : ℕ) : ℤ) ≤ 78*(A.s.m:ℤ)*A.s.unitZ := by
  have u := A.s.object_bounds
  have k := Finset.card_le_card (Finset.filter_subset
    (fun i => t < A.s.visitAt i ∧ x ≤ P.colL i ∧ P.colR i ≤ z) A.objects)
  rw [A.object_count] at k
  have zpos : 0 < A.s.unitZ := A.fixed.scale.pos
  have count : ((P.dips t x z).card:ℤ) ≤ 3*(A.s.m:ℤ) := by unfold dips; omega
  rw [Nat.cast_sum]
  have b := Finset.sum_le_card_nsmul (P.dips t x z) (fun i => (P.dropBy i:ℤ)) (26*A.s.unitZ)
    (fun i _ => P.drop_bound i)
  rw [nsmul_eq_mul] at b
  have c := mul_le_mul_of_nonneg_right count zpos.le
  rw [mul_assoc] at c
  rw [← mul_assoc,mul_comm _ (26:ℤ),mul_assoc] at b
  rw [mul_assoc]
  omega

theorem sweep_limit (t : ℕ) (l : A.gateL ≤ x) (ord : x ≤ z) (r : z ≤ A.gateR) :
    (P.sweepLength t x z:ℤ) ≤ 1200*((A.s.m:ℤ)+1)*A.s.unitZ ∧
    (P.sweepLength t x z:ℤ)%2 = (z-x)%2 := by
  have u := P.depth_sum t x z
  have h := A.frame_sum
  have k : 0 < A.s.unitZ := A.fixed.scale.pos
  have p := mul_nonneg (Int.natCast_nonneg A.s.m) k.le
  unfold gateL at l
  unfold gateR at r
  unfold sweepLength
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.toNat_of_nonneg (by omega)]
  constructor
  · have m := h.2.1
    rw [mul_assoc] at m u
    rw [mul_assoc,add_mul,one_mul]
    omega
  omega

end Assignment
end SquareHP.Rails.Instance
