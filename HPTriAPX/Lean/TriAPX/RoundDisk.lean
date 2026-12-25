module
public import TriAPX.LiftBall

/-! Registered lattice coordinates of a gate or a row test. -/
@[expose] public section
namespace TriAPX
open Finset

structure RoundDisk (X : Finset Site) (o : Site) (R d : ℤ) : Prop where
  inner : ball o (R-10000*d) ⊆ X
  outer : X ⊆ ball o (R+16*d)
  positive : 0 < d
  small : 500000000*d ≤ R

namespace RoofData
variable {w : Word} {f : Fold w} (D : RoofData f)

def chart (E R : ℤ) := D.cycle.roofMap D.time E R

def read (E R : ℤ) (P : ContactPair f) (r : ℤ) :=
  D.chart E R (P.circuit.readCenter r)

noncomputable def body (E R : ℤ) (P : ContactPair f) :=
  P.circuit.disk.image (D.chart E R)

noncomputable def interior (E R : ℤ) (P : ContactPair f) :=
  P.circuit.openSites.image (D.chart E R)

theorem interior_sub (E R : ℤ) (P : ContactPair f) :
    D.interior E R P ⊆ D.body E R P :=
  image_mono _ sdiff_subset

variable {D} {E R : ℤ} (r : D.cycle.Registered D.time E R)
include r

theorem avoid {P Q : ContactPair f} (h : Disjoint P.circuit.disk Q.circuit.disk) :
    Disjoint (D.body E R P) (D.body E R Q) := by
  apply disjoint_left.mpr
  intro z m n
  obtain ⟨x,hx,rfl⟩ := mem_image.mp m
  obtain ⟨y,hy,eq⟩ := mem_image.mp n
  obtain rfl := r.injective eq
  exact disjoint_left.mp h hx hy

end RoofData

namespace LocalUnit.Captured
variable {w : Word} {f : Fold w} {D : RoofData f} {E R e r : ℤ}
    {P : ContactPair f} {U : LocalUnit w} (h : U.Captured P)
    (cap : Isolated w) (sz : U.Sized e r) (reg : D.cycle.Registered D.time E R)
include h cap sz reg

theorem registered :
    ball (D.read E R P r) (r-10000*ceilRoot (e*r)) ⊆ D.interior E R P ∧
    D.body E R P ⊆ ball (D.read E R P r) (r+16*ceilRoot (e*r)) := by
  obtain ⟨a,b⟩ := h.shape cap sz
  unfold RoofData.interior RoofData.body RoofData.read RoofData.chart
  rw [←reg.ball_image,←reg.ball_image]
  exact ⟨image_mono _ a,image_mono _ b⟩

theorem round :
    RoundDisk (D.body E R P) (D.read E R P r) r (ceilRoot (e*r)) := by
  obtain ⟨a,b⟩ := h.registered cap sz reg
  have s := Scale.of_size sz.minimum sz.large
  exact ⟨a.trans (D.interior_sub E R P),b,s.positive,s.sizes.2.2⟩

theorem close {t : Idx w} (endpt : t = U.lo ∨ t = U.hi)
    {z : Site} (m : z ∈ D.body E R P) : gauge (z-D.locate E R t) < 3*r := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp m
  unfold RoofData.locate RoofData.chart
  rw [reg.metric]
  exact h.near_terminal sz cap endpt hy

end LocalUnit.Captured

theorem poles (o : Site) {r : ℤ} (hr : 0 ≤ r) :
    (o.1,o.2-r) ∈ ball o r ∧ (o.1,o.2+r) ∈ ball o r := by
  simp only [mem_ball,gauge_le,Prod.fst_sub,Prod.snd_sub]
  omega

end TriAPX
