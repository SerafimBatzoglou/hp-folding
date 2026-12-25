module

public import HP3D.FlankBudget

/-! Fix the actual schedule of relays, including all complete chains of ordinary donors. -/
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

variable (q : Event) (z : Scene)

def splits := Assembly.selected Bypass.changed q

def pick : Select := fun k i => Begin z.s (jobs q z) (ink z.s z.a z.r) k i ∧
  ∃ x : ℕ, (z.s.frame k).port i = x ∧ splits q ⟨z.s,z.a,z.r,z.fits,(k,x)⟩

def roles := collect z.s (jobs q z) (ink z.s z.a z.r) (pick q z)

def layout := update (roles q z) (jobs q z)

theorem authority : Permitted z.s (jobs q z) (ink z.s z.a z.r) (roles q z) := authorized

theorem scheduled (v : Suitable q) : Valid z.s z.a z.r (roles q z) (jobs q z) :=
  Relay.valid z.fits (Swap.legal (permits v.feasible z.fits))

theorem split_iff : Relay.restored z.s (roles q z) z.i ↔ splits q z := by
  have e (k i : ℕ) : (roles q z k i).first ↔ pick q z k i :=
    Relay.starts (fun _ _ t => t.1)
  constructor
  · rintro ⟨i,t,d⟩
    obtain ⟨y,u,v⟩ := ((e _ i).mp d).2
    obtain rfl : z.i.2 = y := Nat.cast_injective (R:=ℤ) (t.symm.trans u)
    exact v
  intro w
  obtain ⟨i,t,d⟩ := w.2.2
  exact ⟨i,t,(e _ i).mpr ⟨d,z.i.2,t,w⟩⟩

theorem started {i : ℕ} (a : At z i) (h : (roles q z z.i.1 i).first) : splits q z :=
  (split_iff q z).mp ⟨i,a.2,h⟩

theorem unaltered {i : ℕ} (h : roles q z z.i.1 i = .keep) :
    layout q z z.i.1 i = jobs q z z.i.1 i := by
  rw [layout,update,act,Role.edit,ite_eq_left h]

theorem single_kept {i : ℕ} (d : jobs q z z.i.1 i = .one .one) :
    roles q z z.i.1 i = .keep := by
  by_contra e
  have g := (authority q z _ _ e).order
  rw [d] at g
  exact e g.symm

theorem pair_kept {i : ℕ} (a : At z i) (n : ¬Bypass.changed z)
    (d : jobs q z z.i.1 i = .two (if S z then .save else .skip)) :
    roles q z z.i.1 i = .keep := by
  by_contra e
  have g := (authority q z _ _ e).prior
  apply n
  apply (started q z a _).1
  rw [d] at g
  split at g <;> cases u : roles q z z.i.1 i <;> simp [u,Role.prior,Role.first] at *

theorem realized (v : Compatible q) : ∀ᶠ z in bulk, splits q z ↔ Bypass.changed z := by
  filter_upwards [realize v,Bypass.changed_erased] with z a b
  exact ⟨fun h => h.1,fun h => ⟨h,b h,a h⟩⟩


end Side
end Scene
end
end HP3D.Profile
