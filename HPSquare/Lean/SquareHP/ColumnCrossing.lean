module

public import SquareHP.Dip
public import SquareHP.PassSegments

/-! Realize each earlier passage on all five lanes. The excess length
    is twice the depth, independent of both the offset and pass number. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {i t : ℕ} {x z : ℤ}

def colL (i : ℕ) := P.leftX i-A.s.lambdaZ
def colR (i : ℕ) := P.rightX i+A.s.lambdaZ
def dropBy (i : ℕ) := (100*A.s.unitZ-A.s.lambdaZ/2-(P.floorY i-3*(A.s.lambdaZ/8))).toNat

theorem col_order (m : i ∈ A.objects) : P.colL i < P.colR i := by
  have := P.room_across m
  have := A.s.slack_gap
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  unfold colL colR
  omega

theorem dip_shape (m : i ∈ A.objects) (h : A.s.isPass t) :
    Dip (P.colL i) (P.colR i) (P.dipL i t) (P.dipR i t) (P.dipY i t) (A.s.passY t) := by
  have := P.dip_size m h
  have := A.s.lift_range h
  have := A.s.slack_gap
  have l : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  constructor <;> simp only [dipL,dipR,colL,colR] at * <;> omega

theorem through_dip (m : i ∈ A.objects) (h : A.s.isPass t) (early : t < A.s.visitAt i) :
    Across (P.colL i) (P.colR i) (A.s.passY t)
      ((P.colR i-P.colL i).toNat+2*P.dropBy i) (P.PassRegion t) := by
  have d := P.dip_shape m h
  have o := P.col_order m
  have dep := d.depth
  have dist : (A.s.passY t-P.dipY i t).toNat = P.dropBy i := by
    unfold dropBy Size.passY dipY
    omega
  rw [← dist,show (P.colR i-P.colL i).toNat+2*(A.s.passY t-P.dipY i t).toNat =
    (P.colR i-P.colL i+2*(A.s.passY t-P.dipY i t)).toNat by omega]
  apply d.across
  intro e he p zone
  obtain ⟨_,_,_,_⟩ := d
  have := A.s.big
  have := A.s.slack_lower
  unfold Offset at he
  unfold Dip.zone horiz vert at zone
  have col : P.colL i ≤ p.1 ∧ p.1 ≤ P.colR i := by omega
  apply P.from_column m col (by omega)
  refine ⟨?_,?_⟩
  · apply Or.imp_right (fun g => Or.inl (And.intro early g))
    unfold dip
    omega
  intro _ c
  unfold coreDip at c
  omega

theorem through_gap (h : A.s.isPass t) (ord : x ≤ z)
    (free : ∀ i ∈ A.objects, t < A.s.visitAt i → P.colR i ≤ x ∨ z ≤ P.colL i) :
    Across x z (A.s.passY t) (z-x).toNat (P.PassRegion t) := by
  apply Across.straight ord
  intro e he p hp
  have := A.s.big
  have := A.s.slack_lower
  unfold Offset at he
  unfold horiz at hp
  apply P.high_run (by omega) (by omega)
  intro i m u c
  have d := free i m u
  have b := P.dip_shape m h
  have := b.enter
  have := b.exit
  unfold coreDip at c
  omega

end SquareHP.Rails.Instance.Assignment
