module

public import HP3D.EndColumns

/-! Role certificates for a whole prefix. The job immediately after the prefix distinguishes a last pass from an intermediate one. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Assembly
open Relay Trade Run EvenRun Transfer Extension

open Tier
theorem inspect {z : Scene} {w : Role} {q : Event} (h : z.s.interior z.i)
    (d : w ≠ .keep) (e : acts q z w.prior) (r : decideRole w.prior (tag z) (addr z) = w)
    (u : ∀ t ∈ w.extension, space q z t.1 t.2 ∧ issuer (tag z) (offset (addr z) t) = addr z) :
    fits q z w := by
  intro i g
  refine ⟨(index_ok h).1,g.1,d,e i g,?_,fun _ => by rw [g.2]; exact (inner_ok h).1,?_⟩
  · rw [e i g,g.place]
    exact r
  rw [g.place]
  exact u

theorem marks : ∀ᶠ z in bulk, tag z (addr z+(1,0)) = marked (next z) ∧
    tag z (addr z+(0,1)) = marked (low z) ∧
    tag z (addr z+(1,1)) = marked (next (low z)) := by
  filter_upwards [right_addr,low_addr,below.via right_addr] with z a b d
  unfold marked
  have x : tag (next z) = tag z := by
    change ink z.s z.a z.r (color (next z).i.1) = _
    rw [a.1]; rfl
  have y : tag (low z) = tag z := by
    change ink z.s z.a z.r (color (low z).i.1) = _
    rw [b.1]; rfl
  have v : tag (next (low z)) = tag (low z) := by
    change ink z.s z.a z.r (color (next (below.go z)).i.1) = _
    rw [d.1]; rfl
  change (next (low z)).i.1 = _ ∧ addr (next (low z)) = addr (low z)+(1,0) at d
  rw [x,v,y,a.2,d.2,b.2,add_assoc,show ((0,1):Pos)+(1,0) = (1,1) by decide]
  exact ⟨rfl,rfl,rfl⟩

theorem prior_mark : ∀ᶠ z in bulk, tag z (addr z+(-1,0)) = marked (p z) := by
  filter_upwards [before.via right_addr,next_previous] with z h e
  change (next (p z)).i.1 = (p z).i.1 ∧ addr (next (p z)) = addr (p z)+(1,0) at h
  rw [show next (p z) = z from e] at h
  have a : tag z = tag (p z) := by
    change ink z.s z.a z.r (color z.i.1) = _
    rw [h.1]; rfl
  rw [a,h.2,add_assoc,show ((1,0):Pos)+(-1,0) = 0 by decide,add_zero]
  rfl

variable {q : Event} (v : Suitable q)
include v

theorem start : ∀ᶠ z in bulk, launch z → fits q z .start := by
  filter_upwards [interior,lift_job v,start_space v] with z g a b h
  apply inspect g (by decide) (a h.1) rfl
  intro t e
  have m : tag z (addr z) = .demand := red (F_info h.1.1).1
  simp [Role.extension,full] at e
  rcases e with rfl|rfl <;>
    exact ⟨b h _ (by decide),by simp [issuer,Patch.offset,m]⟩

theorem pass : ∀ᶠ z in bulk, transit z → D (next z) → fits q z .pass := by
  filter_upwards [interior,away_job v,marks] with z g a b h d
  apply inspect g (by decide) (a h) _ (by simp [Role.extension])
  simp [decideRole,Role.prior,b.1,red d]

theorem finish : ∀ᶠ z in bulk, transit z → ending z → fits q z .finish := by
  filter_upwards [interior,away_job v,finish_space v,marks,single_after,prior_mark,late_iff]
    with z g a t b f p l h d
  apply inspect g (by decide) (a h)
  · have r : tag z (addr z) = .demand := red (l.mp h.1).1
    simp [decideRole,Role.prior,b.1,blue (f.mp d.1),r,p,red (l.mp h.1).2]
  intro u e
  obtain rfl : u = ((1,1),top) := by simpa [Role.extension] using e
  exact ⟨t d,by simp [issuer,Patch.offset,b.2.2,blank d.2.2]⟩

end Assembly
end Scene
end
end HP3D.Profile
