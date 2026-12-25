module

public import HP3D.SideDestination

/-! At the guard row, interpret left and right relative to the scan at the source. Decode every possible donation, lift and exchange. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Side
open Way Bond Revision Extension

open Assembly Relay Trade EvenRun Tier
open Run Terminal

namespace Table

structure View (s : Source) (t : Target) (g : Guard) (z : Scene) : Prop where
  source : Origin s z
  target : Destination t (low z)
  before : g.before = true ↔ M (low (p (low z)))
  here : g.here = true ↔ M (low (low z))
  after : g.after = true ↔ M (low (next (low z)))
  safe : g.safe = true ↔ Y (low (low z))
  fresh : g.fresh = true ↔ T (low (low z))
  can : Terminal.access z → access t g
  nextBlocked : blocked (next z) ↔ s.double = true ∧ t.follows = true
  fixed : erased (p z) → ¬fixedStart s t = true

theorem perspective : ∀ᶠ z in bulk, readS z ≠ .off →
    View (readS z) (readT (low z)) (readG (low (low z))) z := by
  filter_upwards [origin,below.via destination,below.via Run.forward,below.via Run.backward,
    below.via (below.via prior_bit),below.via (below.via ahead_bit),
    below.via (below.via empty_iff),byZero,Run.forward,Run.backward,
    ahead.via blocked_iff,before.via erase_iff,before.via blocked_iff,first_iff]
    with z o t u v c d e y w a b k j l x
  have s := o x
  let g := readG (low (low z))
  have h : g.here = true ↔ M (low (low z)) := at_bit _ reserved
  have m : g.before = true ↔ M (low (p (low z))) := by
    rw [show low (p (low z)) = p (low (low z)) from v]
    exact c reserved
  have n : g.after = true ↔ M (low (next (low z))) := by
    rw [show low (next (low z)) = next (low (low z)) from u]
    exact d reserved
  refine ⟨s,t,m,h,n,at_bit _ Release.safePos,at_bit _ fresh,?_,?_,?_⟩
  · intro r
    change access (readT (low z)) g = true
    simp only [access,Bool.or_eq_true,Bool.and_eq_true,deny,beq_iff_eq,h,m,n]
    rcases r with f|f
    · exact .inl (.inl ⟨⟨t.first f.1,(e.mp f.2).1⟩,by
        rw [show low (p (low z)) = p (low (low z)) from v]; exact (e.mp f.2).2⟩)
    rcases y.mp f with r|r
    · exact .inl (.inr ⟨t.left f r.1,(signal_not ..).mp r.2⟩)
    exact .inr ⟨t.right f r.1,(signal_not ..).mp r.2⟩
  · rw [s.pair,t.post]
    exact b.trans (by rw [w])
  · intro r
    have q := j.mp (k.mp r).1.1
    simp only [fixedStart,Bool.or_eq_true,s.head,deny,t.previous]
    exact fun f => f.elim (fun i => (l.mp i).2 q.1)
      (fun i => i (by rw [← show low (p z) = p (low z) from a]; exact q.2))

variable {s : Source} {t : Target} {g : Guard} {z : Scene}

theorem View.swap (v : View s t g z) (h : Exchange.event z) : exchange s t g = true := by
  simp only [exchange,Bool.and_eq_true,Bool.or_eq_true,deny,beq_iff_eq,
    v.target.prior,v.before,v.source.middle,v.target.post,v.source.final]
  exact ⟨⟨v.target.unit h.1.1,or_iff_not_imp_left.mpr (fun e => h.1.2 (not_not.mp e))⟩,
    h.2.imp_right And.left⟩

end Table

end Side
end Scene
end
end HP3D.Profile
