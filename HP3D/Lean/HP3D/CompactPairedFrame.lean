module

public import HP3D.CompactPairedLower

/-! Eighteen nonnegative paired coordinates and seven additional graph counts. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Paired

open Local.Batch.Quotient (observe)

structure Input (z : ℕ → ℝ) (l b : ℝ) : Prop where
  pos : ∀ i, 0 ≤ z i
  mass : z 0 = 1
  stats : Range (observe z)
  miss : Adjusted.Original (observe z)
  lower : l ≤ z 2
  upper : z 2 ≤ b
  vmin : 3/40 ≤ z 4
  vmax : z 4 ≤ 1/10
  first : Slot.End z 0 286
  second : Slot.End z 286 0
  left : Data z 0
  right : Data z 286
  leftSlot : Slot.Data z 0
  rightSlot : Slot.Data z 286

theorem input {p : ArcId → ℝ} (h : Flow p) {l b : ℝ}
    (miss : Adjusted.Original (observe (col p))) (g : l ≤ col p 2) (r : col p 2 ≤ b)
    (v : 3/40 ≤ col p 4) (w : col p 4 ≤ 1/10) : Input (col p) l b := by
  have a := fun i => (h.unit i).1
  obtain ⟨n,m,_,_,u,t⟩ := Run.identities h
  obtain ⟨i,j,_⟩ := Run.recovered h
  exact ⟨a,h.constant,h.range,miss,g,r,v,w,Slot.ends a (Merge.forward h) (Slot.slotleft h) n i u,
    Slot.ends a (Merge.reverse h) (Slot.slotright h) m j t,pairedleft h,pairedright h,
    Slot.slotleft h,Slot.slotright h⟩

def coords (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1-z 2-z 3
  | 1 => z 3-z 4/2
  | 2 => z 2-z 1-z 4
  | 3 => z 4-3/40
  | 4 => z 29-z 42
  | 5 => z 42-z 52
  | 6 => z 61+z 52-z 42
  | 7 => z 42-z 61
  | 8 => z 71
  | 9 => z 1-z 29-z 52-z 71
  | 10 => Merge.loss z 0
  | 11 => z 315-z 328
  | 12 => z 328-z 338
  | 13 => z 347+z 338-z 328
  | 14 => z 328-z 347
  | 15 => z 357
  | 16 => z 1-z 315-z 338-z 357
  | 17 => Merge.loss z 286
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

theorem nonnegative {i : ℕ} (pos : ∀ t, 0 ≤ z t) (d : Data z i) (s : Slot.Data z i) :
    0 ≤ z (i+29)-z (i+42) ∧ 0 ≤ z (i+42)-z (i+52) ∧
    0 ≤ z (i+61)+z (i+52)-z (i+42) ∧ 0 ≤ z (i+42)-z (i+61) ∧
    0 ≤ z 1-z (i+29)-z (i+52)-z (i+71) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [s.partI,pos (i+30)]
  · linarith only [d.fourth,pos (i+127)]
  · linarith only [d.third,pos (i+126)]
  · linarith only [d.fifth,pos (i+128)]
  · linarith only [d.omitted,d.rest,pos (i+73)]

theorem Input.nn (h : Input z l b) (i : ℕ) : 0 ≤ coords z i := by
  have g : 0 ≤ 1-z 2-z 3 := by linarith only [show z 2+z 3 ≤ 1 from h.stats.starts]
  have k : 0 ≤ z 3-z 4/2 := by linarith only [show z 4 ≤ 2*z 3 from h.stats.supply]
  have u : 0 ≤ z 2-z 1-z 4 := by linarith only [show z 1+z 4 ≤ z 2 from h.stats.longs]
  have v := sub_nonneg.mpr h.vmin
  have s := h.first.loss0
  have t := h.second.loss0
  obtain ⟨a1,a2,a3,a4,a5⟩ := nonnegative h.pos h.left h.leftSlot
  obtain ⟨b1,b2,b3,b4,b5⟩ := nonnegative h.pos h.right h.rightSlot
  unfold coords
  split <;> first | assumption | exact h.pos _ | exact le_rfl

theorem Input.ny (h : Input z l b) (i : ℕ) : 0 ≤ aux z i := by
  unfold aux
  split <;> first | exact h.pos _ | exact le_rfl

theorem eval7 (q : ℕ → ℝ) (a b c d e f g : ℤ) :
    HP3D.Wide.Tensor.value 7 q (Merge.readVector [a,b,c,d,e,f,g]) =
      q 0*a+q 1*b+q 2*c+q 3*d+q 4*e+q 5*f+q 6*g := by
  simp only [HP3D.Wide.Tensor.value,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  rfl

theorem eval18 (q : ℕ → ℝ) (a b c d e f g h i j k l m n o p r s : ℤ) :
    HP3D.Wide.Tensor.value 18 q (Merge.readVector [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,r,s]) =
      q 0*a+q 1*b+q 2*c+q 3*d+q 4*e+q 5*f+q 6*g+q 7*h+q 8*i+q 9*j+q 10*k+q 11*l+q 12*m+q 13*n+q 14*o+q 15*p+q 16*r+q 17*s := by
  simp only [HP3D.Wide.Tensor.value,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  rfl

end Paired

end
end HP3D.Profile.Compact
