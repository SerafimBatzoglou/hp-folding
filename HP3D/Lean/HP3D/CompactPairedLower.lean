module

public import HP3D.CompactPairedCore

/-! The full PAIRED_CUBIC lower bound on the sheet score in the band from 3/40 to 1/10. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Paired

open Local.Batch.Quotient (observe)

def side (z : ℕ → ℝ) (i j : ℕ) (a b K : ℝ) :=
  core z i j K + extra z i j + near z i j a b (43/100) (53/100)

theorem side_lower {z : ℕ → ℝ} {i j : ℕ} {a b K : ℝ}
    (p : ∀ l, 0 ≤ z l) (r : Range (observe z)) (d : Data z i) (e : Data z j)
    (s : Slot.Data z i) (t : Slot.Data z j) (l : Merge.Counts z i j) (q : Merge.Counts z j i)
    (n : z 1 = z (i+29)+z (i+26)) (m : z 1 = z (j+29)+z (j+26))
    (u : z (i+61) ≤ z (i+29)) (k : 0 ≤ K) (cap : K ≤ 7/2-3/2*z 1*(1+(z 2+z 4)))
    (an : 0 ≤ a) (bn : 0 ≤ b) (av : a ≤ z 2+z 4) (bv : b ≤ 1-(z 2+z 4)) (v : z 4 ≤ 1/10) :
    side z i j a b K ≤ raw z i j :=
  add_le_add (add_le_add (core_price p r d s t l q n m u k cap) (extra_price p d e s t l))
    (near_lower p d e l q s t an bn av bv v (by norm_num) (by norm_num))

def gap (z : ℕ → ℝ) (a b K : ℝ) :=
  let t := z 2+z 4-z 3
  (observe z).base - (9*z 1-Run.discount z)*(z 2+z 4) +
    (19/50*t-361/5000)*(z 29*z 29+z 29*z 315+z 315*z 315) +
    side z 0 286 a b K + side z 286 0 a b K

theorem lower {p : ArcId → ℝ} (h : Flow p) {a b K : ℝ}
    (an : 0 ≤ a) (bn : 0 ≤ b) (av : a ≤ col p 2+col p 4) (bv : b ≤ 1-(col p 2+col p 4))
    (v : col p 4 ≤ 1/10) (k : 0 ≤ K)
    (cap : K ≤ 7/2-3/2*col p 1*(1+(col p 2+col p 4))) :
    gap (col p) a b K ≤ score (col p)-(observe (col p)).target := by
  have d := pairedleft h
  have e := pairedright h
  have s := Slot.slotleft h
  have t := Slot.slotright h
  have l := Merge.forward h
  have q := Merge.reverse h
  have pos := fun j => (h.unit j).1
  obtain ⟨i,j,_⟩ := Run.recovered h
  obtain ⟨n,m,_⟩ := Run.identities h
  have u : 0 ≤ col p 2+col p 4-col p 3 := by
    have y : col p 1+col p 3 ≤ col p 2 := h.range.blocks
    linarith only [y,pos 1,pos 4]
  have A := side_lower pos h.range d e s t l q n m (sub_nonneg.mp i) k cap an bn av bv v
  have B := side_lower pos h.range e d t s q l m n (sub_nonneg.mp j) k cap an bn av bv v
  have C := Merge.tangent u l.right q.right (pos 29) (pos 315)
  have D := kept h
  unfold Merge.squares at D
  dsimp only [gap,Stats.base,observe]
  norm_num at C
  linarith only [A,B,C,D]

def factor (b : ℝ) := 7/2-147/500*(11/10+b)

theorem band {p : ArcId → ℝ} (h : Flow p) {l b : ℝ}
    (miss : (observe (col p)).offer 2 < (observe (col p)).target)
    (v : col p 4 ≤ 1/10) (w : 3/40 ≤ col p 4)
    (l0 : 0 ≤ l) (lg : l ≤ col p 2) (bg : col p 2 ≤ b) (b1 : b ≤ 9/10) :
    gap (col p) (l+3/40) (9/10-b) (factor b) ≤ score (col p)-(observe (col p)).target := by
  have s : col p 1+col p 4 < 271/1000 := h.range.long_cap miss
  have x : col p 1 ≤ 196/1000 := by linarith only [s,w]
  refine lower h (by linarith only [l0]) (sub_nonneg.mpr b1) (add_le_add lg w)
    (by linarith only [bg,v]) v ?_ ?_
  · unfold factor
    linarith only [b1]
  have q := mul_le_mul x
    (show 1+(col p 2+col p 4) ≤ 11/10+b by linarith only [bg,v])
    (add_nonneg zero_le_one (add_nonneg (h.unit 2).1 (h.unit 4).1))
    (by norm_num)
  unfold factor
  linarith only [q]

end Paired

end
end HP3D.Profile.Compact
