module

public import HP3D.ShiftSpare

/-! Both shifted endpoint roles have a full local certificate. The free partner target gives the unique issuer of both extra exterior tokens. -/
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

theorem slide_one {q : Event} (v : Suitable q) : ∀ᶠ z in bulk, intact q z →
    ∀ c, Bypass.Pattern c z → c.2 = false → fits q z .slideSingle := by
  filter_upwards [interior,pair v,marks,high_free v,below.via Bypass.head]
    with z g a b f t h c u d
  have j := (a h).1
  rw [ite_eq_left (u.short d)] at j
  have l := f h (t.mpr ⟨u.single,Bypass.first_empty u⟩)
  apply inspect g (by decide) j
  · simp [decideRole,Role.prior,b.2.1,blue u.single]
  intro r e
  obtain rfl : r = ((0,1),top) := by simpa [Role.extension] using e
  exact ⟨l,by simp [issuer,Patch.offset,b.2.1,blue u.single]⟩

theorem slide_two {q : Event} (v : Suitable q) : ∀ᶠ z in bulk, intact q z →
    ∀ c, Bypass.Pattern c z → c.2 = true → fits q z .slideLong := by
  filter_upwards [interior,pair v,marks,high_free v,below.via Bypass.head,long_partner,
    long_space v] with z g a b f t p l h c u d
  have j := (a h).1
  obtain ⟨w,r⟩ := u.longer d
  rw [ite_eq_right (p w)] at j
  have y := f h (t.mpr ⟨u.single,Bypass.first_empty u⟩)
  obtain ⟨x,o⟩ := l h c u d
  apply inspect g (by decide) j rfl
  intro k e
  simp [Role.extension,full] at e
  rcases e with rfl|rfl|rfl|rfl
  · exact ⟨y,by simp [issuer,Patch.offset,b.2.1,blue u.single]⟩
  · exact ⟨x,by simp [issuer,Patch.offset]⟩
  all_goals exact ⟨o _ (by decide),by simp [issuer,Patch.offset,b.2.2,blank r]⟩

theorem supply {q : Event} (v : Suitable q) : ∀ᶠ z in bulk,
    ∀ c, Bypass.Pattern c z → fed q z := by
  filter_upwards [feed v,all_up] with z a b c h
  apply a _ h.bound h.start h.free
  rw [b _ h.bound]
  exact h.above

end Assembly
end Scene
end
end HP3D.Profile
