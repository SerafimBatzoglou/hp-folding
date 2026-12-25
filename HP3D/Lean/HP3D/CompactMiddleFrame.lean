module

public import HP3D.CompactClearGoal

/-! The unshifted match rate and all start coordinates for the middle gap bands. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Middle
open Four (eval20 differences restrictions fourleft fourright)

open Local.Batch.Quotient (observe)

structure Input (z : ℕ → ℝ) (l b : ℝ) : Prop where
  pos : ∀ i, 0 ≤ z i
  mass : z 0 = 1
  stats : Range (observe z)
  miss : Adjusted.Original (observe z)
  lower : l ≤ z 2
  upper : z 2 ≤ b
  vmin : 0 ≤ z 4
  vmax : z 4 ≤ 1/20
  xlow : 49/1000 ≤ z 1
  ldata : Clear.Data z 0
  rdata : Clear.Data z 286
  first : Slot.End z 0 286
  second : Slot.End z 286 0
  left : Paired.Data z 0
  right : Paired.Data z 286
  leftSlot : Slot.Data z 0
  rightSlot : Slot.Data z 286
  direct : Four.Data z 0
  reverse : Four.Data z 286
  forward : Merge.Counts z 0 286
  backward : Merge.Counts z 286 0
  diff : 0 ≤ z 4-z 61+z 347+z 29-z 315
  diffRev : 0 ≤ z 4-z 347+z 61+z 315-z 29
  firstRun : z 8 ≤ z 7
  otherRun : z 8 ≤ z 3-z 7
  remainder : 0 ≤ z 3-z 7-z 301

theorem input {p : ArcId → ℝ} (h : Flow p) {l b : ℝ}
    (miss : Adjusted.Original (observe (col p))) (g : l ≤ col p 2) (r : col p 2 ≤ b)
    (x : 49/1000 ≤ col p 1) (w : col p 4 ≤ 1/20) : Input (col p) l b := by
  have a := fun i => (h.unit i).1
  obtain ⟨n,m,_,_,u,t⟩ := Run.identities h
  obtain ⟨i,j,_⟩ := Run.recovered h
  exact ⟨a,h.constant,h.range,miss,g,r,a 4,w,x,
    Clear.clearleft h,Clear.clearright h,Slot.ends a (Merge.forward h) (Slot.slotleft h) n i u,
    Slot.ends a (Merge.reverse h) (Slot.slotright h) m j t,Paired.pairedleft h,Paired.pairedright h,
    Slot.slotleft h,Slot.slotright h,fourleft h,fourright h,Merge.forward h,Merge.reverse h,
    (differences h).1,(differences h).2,(restrictions h).1,(restrictions h).2.1,(restrictions h).2.2⟩

def coords (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1-z 2-z 3
  | 1 => z 3-z 4/2
  | 2 => z 2-z 1-z 4
  | 3 => z 4
  | 4 => z 29-z 42
  | 5 => z 42-z 52
  | 6 => z 61+z 52-z 42
  | 7 => z 52-z 71
  | 8 => z 71
  | 9 => z 1-z 29-z 52-z 71
  | 10 => Merge.loss z 0
  | 11 => z 315-z 328
  | 12 => z 328-z 338
  | 13 => z 347+z 338-z 328
  | 14 => z 338-z 357
  | 15 => z 357
  | 16 => z 1-z 315-z 338-z 357
  | 17 => Merge.loss z 286
  | 18 => z 31
  | 19 => z 317
  | _ => 0

def aux (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => z 5
  | 1 => z 6
  | 2 => z 7
  | 3 => z 8
  | 4 => z 23
  | 5 => z 300
  | 6 => z 301
  | _ => 0

variable {z : ℕ → ℝ} {l b : ℝ}

theorem Input.nn (h : Input z l b) (i : ℕ) : 0 ≤ coords z i := by
  have g : 0 ≤ 1-z 2-z 3 := by linarith only [show z 2+z 3 ≤ 1 from h.stats.starts]
  have k : 0 ≤ z 3-z 4/2 := by linarith only [show z 4 ≤ 2*z 3 from h.stats.supply]
  have u : 0 ≤ z 2-z 1-z 4 := by linarith only [show z 1+z 4 ≤ z 2 from h.stats.longs]
  have s := h.first.loss0
  have t := h.second.loss0
  obtain ⟨a1,a2,a3,_,a5⟩ := Paired.nonnegative h.pos h.left h.leftSlot
  obtain ⟨b1,b2,b3,_,b5⟩ := Paired.nonnegative h.pos h.right h.rightSlot
  have p : 0 ≤ z 52-z 71 := by linarith only [h.left.double,h.pos 34]
  have q : 0 ≤ z 338-z 357 := by linarith only [h.right.double,h.pos 320]
  unfold coords
  split <;> first | assumption | exact h.pos _ | exact le_rfl

theorem Input.ny (h : Input z l b) (i : ℕ) : 0 ≤ aux z i := by
  unfold aux
  split <;> first | exact h.pos _ | exact le_rfl

theorem Input.slack (h : Input z l b) :
    0 ≤ z 2-z 1-z 3+Merge.loss z 0-z 29 ∧ 0 ≤ z 2-z 1-z 3+Merge.loss z 286-z 315 := by
  have a := h.ldata
  have c := h.rdata
  unfold Merge.loss
  constructor
  · linarith only [a.group,a.space]
  linarith only [c.group,c.space]

end Middle

end
end HP3D.Profile.Compact
