module

public import SquareHP.WordFrame

/-! Test membership using only coordinates measured in word order.
    Q denotes the ideal strip width in lattice units. -/
@[expose] public section
namespace SquareHP
open Wall

namespace Strip

def Safe (Q Z : ℤ) (p : Site) : Prop := 2100*Z ≤ p.1 ∧ p.1 ≤ Q-2100*Z

instance (Q Z : ℤ) (p : Site) : Decidable (Safe Q Z p) := by unfold Safe; infer_instance

def Fits (Q Z e z : ℤ) (p : Site) : Prop :=
  -e ≤ p.1-z ∧ p.1+z ≤ Q+e ∧ -e ≤ p.2-z ∧ p.2+z ≤ 100*Z+e

def Range (Q Z : ℤ) (p : Site) : Prop :=
  -1201*Z ≤ p.1 ∧ p.1 ≤ Q+1201*Z ∧ -1726*Z ≤ p.2 ∧ p.2 ≤ 1176*Z

variable {S Q Z d l z : ℤ} {r : Bool} {p q : Site}

theorem transform (K : Scale S Z d l) (width : Q ≤ S ∧ S ≤ Q+d)
    (size : z ≤ 44*Z) (B : MobileBounds S Z d l z p)
    (error : supDist q (target S Z l r p) ≤ 100*d) :
    Range Q Z q ∧ (Safe Q Z q → Fits Q Z (256*d) z q) := by
  have := K.positive
  have := K.small
  have := B.rough
  simp only [supDist,max_le_iff,target] at error
  constructor
  · unfold Range
    split at error <;> omega
  intro safe
  unfold Safe at safe
  have a : 2050*Z ≤ p.1+l ∧ p.1+l ≤ S-2050*Z := by split at error <;> omega
  have := B.fits a.1 a.2
  unfold Fits
  split at error <;> omega

theorem Fits.move {e b : ℤ} (h : Fits Q Z e z p) (m : supDist p q ≤ b) :
    Fits Q Z (e+b) z q := by
  unfold Fits at *
  simp only [supDist,max_le_iff] at m
  omega

end Strip

namespace Rails.Size.Plan
variable (P : Plan)

def QZ : ℤ := P.FZ+4000*(P.Z:ℤ)
def safe (f : Fold P.word) (j : ℕ) := Strip.Safe P.QZ P.Z (P.center f j)
instance (f : Fold P.word) (j : ℕ) : Decidable (P.safe f j) := by unfold safe; infer_instance

theorem QZ_width (H : P.Scaled) : P.QZ ≤ P.S ∧ (P.S:ℤ) ≤ P.QZ+P.wallMargin := by
  have := P.S_eq
  have := H.wall_size
  have := P.size.weight_margin
  have : (118*(P.size.anchor-31):ℕ) ≤ P.size.ordinaryMass := by
    unfold ordinaryMass largest
    omega
  unfold QZ
  omega

variable {P} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {x y : P.program.Entry f} {U : P.program.Brackets f x y}
  {A : Chart} {r : Bool} {l : ℤ} {h : Program.Block 10} {j : ℕ}

theorem Confinement.strip (C : P.Confinement f low U A r l) (S : P.Scaled)
    (G : P.Cluster f low h j) :
    Strip.Range P.QZ P.Z (P.center f j) ∧
      (P.safe f j → Strip.Fits P.QZ P.Z (256*P.wallMargin) (P.z 10 j) (P.center f j)) := by
  apply Strip.transform C.scale (P.QZ_width S) _ (C.mobile S G) (C.located j)
  have := (S.mobile _ G.valid).2
  change ((2*P.radii j:ℕ):ℤ) ≤ 44*(P.Z:ℤ)
  omega

theorem center_distance {g : Program.Block 10} {k : ℕ}
    (G : P.Cluster f low h j) (E : P.Cluster f low g k)
    (S : P.Scaled) (n : j ≠ k) :
    (P.z 10 j:ℤ)+P.z 10 k-20*P.wallMargin < supDist (P.center f j) (P.center f k) := by
  unfold center
  rw [Chart.locate_sup]
  have := G.distance E S (fun _ => n)
  have := P.cut_le_wall S h G.valid
  have := P.cut_le_wall S g E.valid
  omega

end Rails.Size.Plan
end SquareHP
