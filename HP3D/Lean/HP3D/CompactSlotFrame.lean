module

public import HP3D.CompactIntervals

/-! The order-independent hypotheses and the two possible assignments of the scan columns. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Slot

open Local.Batch.Quotient (observe)

structure End (z : ℕ → ℝ) (i j : ℕ) : Prop where
  nx : z (i+29) ≤ z 1
  un : z (i+61) ≤ z (i+29)
  uv : z (i+61) ≤ z 4
  ur : z (i+61) ≤ z 3
  delta : z (i+29)-z (j+29) ≤ z (i+61)
  ratio : z (i+29) ≤ 2*z (j+29)
  loss0 : 0 ≤ Merge.loss z i
  lossR : Merge.loss z i ≤ z 3
  lossV : Merge.loss z i ≤ z 4
  joint : z (i+61)+z (j+61)-z 4 ≤ Merge.loss z i

structure Input (z : ℕ → ℝ) (l b : ℝ) : Prop where
  pos : ∀ i, 0 ≤ z i
  mass : z 0 = 1
  stats : Range (observe z)
  miss : Adjusted.Original (observe z)
  lower : l ≤ z 2
  upper : z 2 ≤ b
  vmin : 1/10 ≤ z 4
  vmax : z 4 ≤ 1/8
  first : End z 0 286
  second : End z 286 0
  both : ∀ m : Vector.Matrix, Vector.Paired 78 m →
    ∀ i < 78, 0 ≤ Vector.amount z i m ∧ 0 ≤ Vector.amount (z ∘ Vector.exchange) i m

theorem ends {z : ℕ → ℝ} {i j : ℕ} (p : ∀ t, 0 ≤ z t)
    (a : Merge.Counts z i j) (b : Data z i) (n : z 1 = z (i+29)+z (i+26))
    (u : 0 ≤ z (i+29)-z (i+61)) (v : z (i+61) ≤ z 4) :
    End z i j := by
  refine ⟨by linarith only [n,p (i+26)],sub_nonneg.mp u,v,a.runs,a.unpaired,
    a.twice,sub_nonneg.mpr a.pairs,?_,?_,a.combined⟩
  · unfold Merge.loss
    linarith only [b.groups]
  unfold Merge.loss
  linarith only [b.mergers]

theorem input {p : ArcId → ℝ} (h : Flow p) {l b : ℝ}
    (miss : Adjusted.Original (observe (col p))) (g : l ≤ col p 2) (r : col p 2 ≤ b)
    (v : 1/10 ≤ col p 4) (w : col p 4 ≤ 1/8) : Input (col p) l b := by
  have a := fun i => (h.unit i).1
  obtain ⟨n,m,_,_,u,t⟩ := Run.identities h
  obtain ⟨i,j,_⟩ := Run.recovered h
  exact ⟨a,h.constant,h.range,miss,g,r,v,w,ends a (Merge.forward h) (slotleft h) n i u,
    ends a (Merge.reverse h) (slotright h) m j t,fun _ q => q p h⟩

theorem exchange_twice (z : ℕ → ℝ) : (z ∘ Vector.exchange) ∘ Vector.exchange = z := by
  funext i
  simp only [Function.comp_apply,Vector.exchange,Bool.and_eq_true,decide_eq_true_eq]
  congr 1
  split_ifs <;> omega

theorem Input.swap {z : ℕ → ℝ} {l b : ℝ} (h : Input z l b) : Input (z ∘ Vector.exchange) l b := by
  have e : End (z ∘ Vector.exchange) 0 286 := by
    obtain ⟨u,v,w,x,y,a,b',c,d,t⟩ := h.second
    exact ⟨u,v,w,x,y,a,b',c,d,t⟩
  have f : End (z ∘ Vector.exchange) 286 0 := by
    obtain ⟨u,v,w,x,y,a,b',c,d,t⟩ := h.first
    exact ⟨u,v,w,x,y,a,b',c,d,t⟩
  refine ⟨fun i => h.pos _,h.mass,h.stats,h.miss,h.lower,h.upper,h.vmin,h.vmax,e,f,?_⟩
  intro m q i hi
  rw [exchange_twice]
  exact (h.both m q i hi).symm

theorem gap_swap (z : ℕ → ℝ) (α K : ℝ) :
    gap (z ∘ Vector.exchange) α K = gap z α K := by
  have a : scan (z ∘ Vector.exchange) 0 286 K = scan z 286 0 K := rfl
  have b : scan (z ∘ Vector.exchange) 286 0 K = scan z 0 286 K := rfl
  have c : observe (z ∘ Vector.exchange) = observe z := rfl
  unfold gap Run.discount
  rw [a,b,c]
  norm_num [Function.comp,Vector.exchange]
  ring

end Slot

end
end HP3D.Profile.Compact
