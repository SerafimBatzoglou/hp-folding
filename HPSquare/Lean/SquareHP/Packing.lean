module

public import SquareHP.Printed
import Mathlib.Tactic.Linarith

/-! The two hypotheses of WELLS, with each square addressed by
    its piece label and its index inside that piece. -/
@[expose] public section
namespace SquareHP
namespace Strip

structure Packing {ι : Type} (I dead : Finset ι) (len : ι → ℕ)
    (rad : ι → ℕ → ℤ) (pos : ι → ℕ → Site) (axis : ι → Site) (Q Z e : ℤ) : Prop where
  subset : dead ⊆ I
  unit : ∀ i ∈ I, i ∉ dead → axis i ∈ dirs
  step : ∀ i ∈ I, i ∉ dead → ∀ j, j+1 < len i →
    pos i (j+1) = shift (pos i j) (axis i) (rad i j + rad i (j+1))
  fits : ∀ i ∈ I, i ∉ dead → ∀ j, j < len i → Fits Q Z e (rad i j) (pos i j)
  apart : ∀ i ∈ I, i ∉ dead → ∀ k ∈ I, k ∉ dead → i ≠ k →
    ∀ j, j < len i → ∀ t, t < len k →
      rad i j + rad k t - e ≤ supDist (pos i j) (pos k t)

theorem moved_pair {p q x y : Site} {a b d : ℤ}
    (h : a+b-20*d < supDist p q) (u : supDist p x ≤ 30*d) (v : supDist q y ≤ 30*d) :
    a+b-300*d ≤ supDist x y := by
  simp only [supDist,max_le_iff,lt_max_iff] at h u v ⊢
  omega

end Strip

namespace Rails.Size.Plan
open Strip
variable {ι : Type} (P : Plan) (start : ι → ℕ) (f : Fold P.word)

def pieceRadius (i : ι) (j : ℕ) : ℤ := P.z 10 (start i+j)
def position (i : ι) (j : ℕ) : Site := P.straighten f (start i) (start i+j)
def heading (i : ι) : Site := P.vector f (start i)
def tolerance := 300*P.wallMargin

theorem precision_bound (S : P.Scaled) (T : P.FrameBound) :
    0 < P.tolerance ∧ 10^19*((P.size.m:ℤ)+1)^6 * P.tolerance ≤ P.Z := by
  have a := P.fine S T
  have b : 0 < P.wallMargin := by have := S.wall_size; have := P.size.weight_margin; omega
  have c := mul_nonneg (pow_nonneg (by omega : 0 ≤ (P.size.m:ℤ)+1) 6) b.le
  unfold tolerance
  exact ⟨by omega,by linarith only [a,c]⟩

theorem position_step (i : ι) (j : ℕ) :
    P.position start f i (j+1) = shift (P.position start f i j) (P.heading start f i)
      (P.pieceRadius start i j + P.pieceRadius start i (j+1)) := by
  unfold position heading pieceRadius
  rw [← Nat.add_assoc,P.straighten_succ f (by omega)]
  rfl

namespace Printed
variable {P start f} {I : Finset ι} {len : ι → ℕ} (C : P.Printed I start len)
  (low : 672*(P.size.ceiling-f.score) < P.size.mobile) (S : P.Scaled) (T : P.FrameBound)
include C S T

theorem packing : Packing I (P.missing I start len f low) len
    (P.pieceRadius start) (P.position start f) (P.heading start f) P.QZ P.Z P.tolerance := by
  obtain ⟨x,y,U,A,r,l,B⟩ := P.confine f low S T
  refine ⟨Finset.filter_subset _ _,fun _ h n => (C.measured h n S).1,
    fun i _ _ j _ => P.position_step start f i j,?_,?_⟩
  · intro i a b j h
    obtain ⟨G,g⟩ := C.cluster a b h
    have m := ((B.strip S G).2 g).move ((C.measured a b S).2 j h)
    have := B.scale.positive
    unfold Fits at m
    unfold Fits tolerance position pieceRadius
    omega
  intro i a b k u v n j h t w
  exact moved_pair
    (center_distance (C.cluster a b h).1 (C.cluster u v w).1 S (C.toCatalog.distinct a u n h w))
    ((C.measured a b S).2 j h) ((C.measured u v S).2 t w)

theorem extract (R : P.LargeRadii) :
    0 < P.tolerance ∧ 10^19*((P.size.m:ℤ)+1)^6 * P.tolerance ≤ P.Z ∧
    (P.missing I start len f low).card*3 ≤ 400*(P.size.ceiling-f.score)+3*66690 ∧
    Packing I (P.missing I start len f low) len
      (P.pieceRadius start) (P.position start f) (P.heading start f) P.QZ P.Z P.tolerance :=
  ⟨(P.precision_bound S T).1,(P.precision_bound S T).2,C.cost S T R,C.packing low S T⟩

end Printed
end Rails.Size.Plan
end SquareHP
