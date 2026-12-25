module

public import HP3D.EndSites

/-! The physical credit bound for any set of restored stations, applied to the terminal policy. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
namespace Endcap
variable {s : Slide} {a : Gaps} {r k i : ℕ} {x u : ℤ} {t : Tier}

def remain (h : r+s.len ≤ a.length) (p : Ix → Prop) :=
  (Release.losses h).filter (fun i => ¬p i)
def moving (h : r+s.len ≤ a.length) (p : Ix → Prop) :=
  (Release.saves h).filter (fun i => ¬p i)

def supported (h : r+s.len ≤ a.length) (p : Ix → Prop) := ∃ B,
  credit (Profile.segment a r s.len) B ≤ 10*gain 6 (Profile.segment a r s.len) + 176280 ∧
  s.plane \ (remain h p).image old ⊆ B ∧ ∀ i ∈ moving h p, moved i ∈ B \ s.plane

variable (h : r+s.len ≤ a.length)

theorem support : supported h (back h) := by
  obtain ⟨B,c,b⟩ := earns h
  refine ⟨B,c,?_,?_⟩
  · intro z e
    obtain ⟨l,f⟩ := mem_sdiff.mp e
    rw [s.plane_eq] at l
    obtain ⟨i,v,rfl⟩ := mem_image.mp l
    have n : ¬ (Release.removed h i ∧ ¬back h i) :=
      fun w => f (mem_image_of_mem old (mem_filter.mpr ⟨mem_filter.mpr ⟨v,w.1⟩,w.2⟩))
    have g : s.band i.2 := by
      by_contra t
      apply n
      refine ⟨.inl t,?_⟩
      rintro ⟨_,p|p⟩
      · exact t p.1.1.1
      exact t p.1.1
    exact present h b (grid_mem.mp v).1 g fun w =>
      not_not.mp fun u => n ⟨.inr w,u⟩
  intro i f
  obtain ⟨e,n⟩ := mem_filter.mp f
  obtain ⟨l,g,v,d⟩ := mem_filter.mp e
  exact mem_sdiff.mpr ⟨displaced_at h b (grid_mem.mp l).1 (inner_ok g) v n d,moved_not _ _⟩

variable (p : Ix → Prop)
theorem moving_sub : moving h p ⊆ remain h p := by
  intro i v
  obtain ⟨e,n⟩ := mem_filter.mp v
  exact mem_filter.mpr ⟨Release.save_sub h e,n⟩

theorem recovered_all {B : Finset Site} (b : ∀ i ∈ moving h p, moved i ∈ B \ s.plane) :
    Restored (moving h p) old moved Slide.retained upper s.plane B ((remain h p).image old) := by
  refine ⟨fun i e => mem_image_of_mem old (moving_sub h p e),b,?_,
    fun _ l => upper_in (mem_filter.mp (mem_filter.mp l).1).2.1,
    fun i _ => regular i,fun i _ => recovered i,fun i _ => refund i,
    old_inj.injOn,moved_inj.injOn,fun i _ => different i,fun i _ j _ => no_reverse i j⟩
  intro i f
  have e := (mem_filter.mp (mem_filter.mp f).1).2
  have z : (remain h p).image old ⊆ Release.holes h := image_mono old (filter_subset ..)
  exact mem_sdiff.mpr ⟨retained_in e.1,fun q => Release.free_next h e (z q)⟩

end Endcap
end
end HP3D.Lower.Patch
