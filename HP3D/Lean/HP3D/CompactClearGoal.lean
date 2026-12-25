module

public import HP3D.CompactClearMargin

/-! Confine the exceptional case to positive gap rate below .204. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Clear

open Local.Batch.Quotient (observe)
open Runs.Strip.Detour.Library

theorem substitute {p : ArcId → ℝ} (h : Flow p) (a : (observe (col p)).Region)
    (g : 204/1000 ≤ col p 2) (v : col p 4 ≤ 1/20)
    (short : (observe (col p)).offer 9 < (observe (col p)).target)
    (hit : (observe (col p)).target ≤ (observe (col p)).offer 32) :
    (observe (col p)).target ≤ score (col p) := by
  have pos := fun i => (h.unit i).1
  have wd : col p 2 + 11/100*col p 4 + 61/100*col p 3 < 244/1000 := a.width
  have xu : col p 1 < 52/1000 := a.upper
  have s : 2/3 ≤ 1-(col p 2+col p 4)-col p 3 := by linarith only [g,v,wd,pos 4]
  have c : col p 2+col p 4+2*col p 1 ≤ 9/4*(col p 2+col p 4-col p 3) := by
    linarith only [g,wd,xu,pos 4]
  obtain ⟨n,m,_,_,r,q⟩ := Run.identities h
  obtain ⟨i,j,_⟩ := Run.recovered h
  have l := Slot.ends pos (Merge.forward h) (Slot.slotleft h) n i r
  have t := Slot.ends pos (Merge.reverse h) (Slot.slotright h) m j q
  have B := both_gain (pos 29) (pos 315) (pos 61) (pos 347) l.nx t.nx (pos 3) s c
    (by linarith only [g,wd,pos 4]) l.uv t.uv (by linarith only [g,xu,pos 4]) l.ratio t.ratio
  have A := margin h.range a g v short hit
  change (7*col p 1+2*col p 4)*(col p 2+col p 4) ≤
    (observe (col p)).base + 23/8*(col p 1)^2+3*col p 1*col p 4 at A
  by_contra! bad
  have C := Cubic.short h (by linarith only [xu]) bad
  linarith only [A,B,C]

theorem unmatched {z : Stats} (r : Range z) (q : z.offer 32 < z.target) :
    49/1000 ≤ z.x := by
  simp only [Stats.offer,Stats.target,Stats.U] at q
  linarith only [q,r.starts,r.blocks,r.nonneg,r.matched]

structure Interior (z : Stats) : Prop extends Adjusted.Interior z where
  long : 49/1000 ≤ z.x

def Remaining := ∀ p : ArcId → ℝ, Flow p → DomainLeft (observe (col p)) →
  col p 4 < 1/20 → (Interior (observe (col p)) ∨
    (col p 2 < 204/1000 ∧ (observe (col p)).Region ∧
      (observe (col p)).target ≤ (observe (col p)).offer 32)) →
  (observe (col p)).target ≤ score (col p)

theorem residual (r : Remaining) : Four.Remaining := by
  intro p h d v
  rcases d.split with ⟨q,b⟩|⟨q,b⟩
  · exact r p h d v (.inl ⟨Adjusted.interior d q b,unmatched h.range q⟩)
  rcases lt_or_ge (col p 2) (204/1000) with g|g
  · exact r p h d v (.inr ⟨g,b,q⟩)
  exact substitute h b g v.le (d.miss 9 (by decide +kernel)) q

theorem after_clearance (s : Verified (Train.bill .steep)) (p : Verified Dense.basic)
    (w : ∀ i ∈ pending, Affine.Paid i) (r : Remaining) : ThreeQuarters :=
  Four.after_four s p w (residual r)

end Clear

end
end HP3D.Profile.Compact
