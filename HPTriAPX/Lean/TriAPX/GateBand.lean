module
public import TriAPX.AssignedDisks

/-! Bound the low part of an actual supply route by the nominal bottom
interval, expanded by less than a quarter cell step. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
open Formula
variable (P : Dimensions)

def band := 6*((P.q : ℤ)+1)*P.m + 3*P.m
def top := -2*P.M + P.band
def edgeX (i : Fin P.N) (b : Bool) := cellIndex i (edge b)*P.step
def push (b : Bool) := if b then (0 : ℤ) else P.M-P.D.width-2

theorem bandSize :
    3*P.m ≤ P.band ∧
    4*(P.band+P.T+3*P.D.K+P.D.width+2) < P.step ∧
    P.top < -P.T-3*P.D.K := by
  have := P.sizes
  have := P.localMin
  have := P.D.scales
  have := P.grid
  have := P.scaleSeparation
  have := P.layerFit
  have := le_mul_of_one_le_left (show 0 ≤ P.m by omega)
    (show 1 ≤ (P.q : ℤ)+1 by omega)
  unfold top band
  rw [mul_assoc 6]
  omega

theorem edgeEq (i : Fin P.N) (b : Bool) :
    P.edgeX i b = P.column i + (if b then 0 else -P.M) := by
  unfold edgeX cellIndex column edge
  rw [P.grid.1]
  cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> ring

private theorem bottomRange {M T K w d step x y : ℤ} (b : Bool)
    (high : y ≤ -2*M+d) (size : 4*(d+T+3*K+w+2) < step)
    (pos : 0 < w) (k : 0 < K) (t : 0 < T) (d0 : 0 ≤ d)
    (inBall : gauge ((x-M,y+T)-(-(if b then 0 else M-w-2),-3*K-M)) ≤ M) :
    (if b then 0 else -M) - step/4 ≤ x ∧ x ≤ (if b then 0 else -M)+M+step/4 := by
  rw [gauge_le] at inBall
  simp only [Prod.fst_sub,Prod.snd_sub] at inBall
  split_ifs at * <;> omega

variable {P} {C : P.D.Catalog} (Z : C.Placement) (x : C.Id) (rev : Bool) {z : Site}

theorem bottomBand (i : Fin P.N) (b : Bool) (rad : C.radius x.1 x.2 = P.M)
    (up : Z.up x = false) (origin : Z.origin x = (P.gate i,-P.T))
    (displace : Z.offset x = P.push b) (h : (Z.path x rev).visits z) (low : z.2 ≤ P.top) :
    P.edgeX i b-P.step/4 ≤ z.1 ∧ z.1 ≤ P.edgeX i b+P.M+P.step/4 := by
  obtain ⟨u,v,e⟩ := (Z.visits x rev z).mp h
  rw [DiskLabels.Catalog.Placement.move,up,origin,ite_eq_right (by decide)] at e
  have ex : u.1 + (P.column i+P.M) = z.1 := congrArg Prod.fst e
  have ey : u.2 + -P.T = z.2 := congrArg Prod.snd e
  have sz := P.bandSize
  have v₁ : gauge (u-(-Z.offset x,-3*P.D.K-C.radius x.1 x.2)) ≤ C.radius x.1 x.2 ∨
      (|u.1| ≤ P.port ∧ -3*P.D.K ≤ u.2) := ((Z.unit x).slide_clear v).1
  rcases v₁ with inBall|near
  · rw [rad,displace] at inBall
    have eq : u = (z.1-P.column i-P.M,z.2+P.T) := Prod.ext (by simp only; omega) (by simp only; omega)
    rw [eq] at inBall
    have := P.sizes
    have := P.D.scales
    have := P.localMin
    have a := bottomRange (x := z.1-P.column i) b low sz.2.1 P.D.scales.1
      (by omega) P.sizes.1 (by omega) inBall
    rw [P.edgeEq]
    omega
  omega

end TriAPX.Patch.Dimensions
