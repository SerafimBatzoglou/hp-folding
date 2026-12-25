module

public import HP3D.CompactSlotScan

/-! The sheet minus the target dominates the actual cubic of SLOT_CUBIC (3). -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Slot

open Local.Batch.Quotient (observe)

def gap (z : ℕ → ℝ) (α K : ℝ) :=
  let t := z 2+z 4-z 3
  (observe z).base - (9*z 1-Run.discount z)*(z 2+z 4) +
    (19/50*t-361/5000)*(z 29*z 29+z 29*z 315+z 315*z 315) +
    scan z 0 286 K + scan z 286 0 K +
    W α (z 2) (z 3) (z 4) (z 1) (z 29) (z 315) (z 347) +
    W α (z 2) (z 3) (z 4) (z 1) (z 315) (z 29) (z 61)

theorem lower {p : ArcId → ℝ} (h : Flow p) {α K : ℝ} (v : col p 4 ≤ 1/8)
    (l : 0 ≤ α) (u : α ≤ col p 2+col p 4) (k : 59/20 ≤ K)
    (cap : K ≤ 7/2-3/2*col p 1*(1+(col p 2+col p 4))) :
    gap (col p) α K ≤ score (col p)-(observe (col p)).target := by
  have a := slotleft h
  have b := slotright h
  have d := Merge.forward h
  have e := Merge.reverse h
  have pos := fun i => (h.unit i).1
  obtain ⟨i,j,_⟩ := Run.recovered h
  obtain ⟨n,m,_⟩ := Run.identities h
  have t : 0 ≤ col p 2+col p 4-col p 3 := by
    have y : col p 1+col p 3 ≤ col p 2 := h.range.blocks
    linarith only [y,pos 1,pos 4]
  have A := lower_scan pos h.range a b d e n m (sub_nonneg.mp i) k cap
  have B := lower_scan pos h.range b a e d m n (sub_nonneg.mp j) k cap
  have C := bound pos a b v n m l u h.range.used
  have D := bound pos b a v m n l u h.range.used
  have E := Merge.tangent t d.right e.right (pos 29) (pos 315)
  have F := kept h
  unfold Merge.squares at F
  dsimp only [gap,Stats.base,observe]
  norm_num [observe] at C D E
  linarith only [A,B,C,D,E,F]

def factor (b : ℝ) := 7/2-513/2000*(1+b+1/8)

theorem band {p : ArcId → ℝ} (h : Flow p) {l b : ℝ}
    (miss : (observe (col p)).offer 2 < (observe (col p)).target)
    (v : col p 4 ≤ 1/8) (w : 1/10 ≤ col p 4)
    (l0 : 0 ≤ l) (lg : l ≤ col p 2) (bg : col p 2 ≤ b) (b1 : b ≤ 1) :
    gap (col p) (l+1/10) (factor b) ≤ score (col p)-(observe (col p)).target := by
  have s : col p 1+col p 4 < 271/1000 := h.range.long_cap miss
  have x : col p 1 ≤ 171/1000 := by linarith only [s,w]
  refine lower h v (by linarith only [l0]) (add_le_add lg w) ?_ ?_
  · unfold factor
    linarith only [b1]
  have q := mul_le_mul x
    (show 1+(col p 2+col p 4) ≤ 1+b+1/8 by linarith only [bg,v])
    (add_nonneg zero_le_one (add_nonneg (h.unit 2).1 (h.unit 4).1))
    (by norm_num)
  unfold factor
  linarith only [q]

end Slot

end
end HP3D.Profile.Compact
