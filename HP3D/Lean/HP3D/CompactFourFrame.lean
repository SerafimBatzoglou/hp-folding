module

public import HP3D.CompactFourFacts

/-! The exact-two coordinate and the two optional start counts. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Four

open Local.Batch.Quotient (observe)

structure Input (z : ℕ → ℝ) (l b : ℝ) : Prop where
  pos : ∀ i, 0 ≤ z i
  mass : z 0 = 1
  stats : Range (observe z)
  miss : Adjusted.Original (observe z)
  lower : l ≤ z 2
  upper : z 2 ≤ b
  vmin : 1/20 ≤ z 4
  vmax : z 4 ≤ 3/40
  first : Slot.End z 0 286
  second : Slot.End z 286 0
  left : Paired.Data z 0
  right : Paired.Data z 286
  leftSlot : Slot.Data z 0
  rightSlot : Slot.Data z 286
  direct : Data z 0
  reverse : Data z 286
  forward : Merge.Counts z 0 286
  backward : Merge.Counts z 286 0
  diff : 0 ≤ z 4-z 61+z 347+z 29-z 315
  diffRev : 0 ≤ z 4-z 347+z 61+z 315-z 29
  firstRun : z 8 ≤ z 7
  otherRun : z 8 ≤ z 3-z 7
  remainder : 0 ≤ z 3-z 7-z 301

theorem input {p : ArcId → ℝ} (h : Flow p) {l b : ℝ}
    (miss : Adjusted.Original (observe (col p))) (g : l ≤ col p 2) (r : col p 2 ≤ b)
    (v : 1/20 ≤ col p 4) (w : col p 4 ≤ 3/40) : Input (col p) l b := by
  have a := fun i => (h.unit i).1
  obtain ⟨n,m,_,_,u,t⟩ := Run.identities h
  obtain ⟨i,j,_⟩ := Run.recovered h
  exact ⟨a,h.constant,h.range,miss,g,r,v,w,Slot.ends a (Merge.forward h) (Slot.slotleft h) n i u,
    Slot.ends a (Merge.reverse h) (Slot.slotright h) m j t,Paired.pairedleft h,Paired.pairedright h,
    Slot.slotleft h,Slot.slotright h,fourleft h,fourright h,Merge.forward h,Merge.reverse h,
    (differences h).1,(differences h).2,(restrictions h).1,(restrictions h).2.1,(restrictions h).2.2⟩

def coords (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1-z 2-z 3
  | 1 => z 3-z 4/2
  | 2 => z 2-z 1-z 4
  | 3 => z 4-1/20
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
  have v := sub_nonneg.mpr h.vmin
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

theorem eval20 (q : ℕ → ℝ) (a b c d e f g h i j k l m n o p r s t u : ℤ) :
    HP3D.Wide.Tensor.value 20 q (Merge.readVector [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,r,s,t,u]) =
      q 0*a+q 1*b+q 2*c+q 3*d+q 4*e+q 5*f+q 6*g+q 7*h+q 8*i+q 9*j+q 10*k+q 11*l+
      q 12*m+q 13*n+q 14*o+q 15*p+q 16*r+q 17*s+q 18*t+q 19*u := by
  simp only [HP3D.Wide.Tensor.value,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  rfl

end Four

end
end HP3D.Profile.Compact
