module

public import HP3D.RelayReport

/-! Keep any approved subset of exchanges when restoring additional deleted stations. A retired site cannot be on the plane or be a credited exchange tip. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Relay

open Endcap
variable {s : Slide} {a : Gaps} {n : ℕ} {B : Finset Site} {I : Finset Ix}

def retiredBy (s : Slide) (p : Ix → Prop) := (s.grid.filter p).image moved
def joint (h : n+s.len ≤ a.length) (p : Ix → Prop) (i : Ix) := back h i ∨ p i

structure Keeps (h : n+s.len ≤ a.length) (p : Ix → Prop)
    (I : Finset Ix) (B : Finset Site) : Prop where
  ready : ∀ z ∈ I, Swap.Ready h z
  background : Release.pays s (Endcap.chart h) (B ∪ retiredBy s p)
  swaps : Release.pays s (Swap.chart h (Swap.jobs s I)) (B ∪ retiredBy s p)
  present : ∀ z ∈ s.grid, p z → Slide.old z ∈ B
  deleted : ∀ z ∈ s.grid, p z → Release.removed h z

variable {h : n+s.len ≤ a.length} {p : Ix → Prop}

theorem plane_only {x : Site} (b : x ∈ B ∪ retiredBy s p) (g : x ∈ s.plane) : x ∈ B := by
  rcases mem_union.mp b with e|e
  · exact e
  obtain ⟨i,_,rfl⟩ := mem_image.mp e
  exact (moved_not s i g).elim

theorem outside {i : Ix} (b : moved i ∈ B ∪ retiredBy s p)
    (g : i ∈ s.grid → p i → False) : moved i ∈ B := by
  rcases mem_union.mp b with e|e
  · exact e
  obtain ⟨j,t,d⟩ := mem_image.mp e
  obtain rfl := moved_inj d
  exact (g (mem_filter.mp t).1 (mem_filter.mp t).2).elim

namespace Keeps
variable (v : Keeps h p I B)
include v

theorem volume_gain : volume (B \ I.image Swap.tipAt) + 4*I.card ≤ volume B := by
  apply Swap.count_edges (s:=s) (fun z g => (v.ready z g).inner)
  · intro x b
    have t := Swap.tips v.ready v.swaps b
    obtain ⟨j,g,rfl⟩ := mem_image.mp b
    exact outside t fun l u => (v.ready j g).prev (v.deleted _ l u)
  intro z g
  have d := Swap.neighbors v.ready v.background z g
  have t := v.ready z g
  have k := (s.target_ok (active_ok t.inner)).1
  have f (i : Ix) (y : i.1 ≤ s.last) (q : ¬Release.removed h i)
      (b : old i ∈ B ∪ retiredBy s p) : old i ∈ B := by
    apply plane_only b
    have e : s.band i.2 := not_not.mp (fun l => q (.inl l))
    rw [s.plane_eq]
    apply mem_image_of_mem old
    rw [grid_mem]
    exact ⟨y,by unfold band at e; omega⟩
  exact ⟨f _ k t.prev d.1,f _ k t.aligned d.2⟩

theorem stations : s.plane \ (remain h (joint h p)).image old ⊆ B \ I.image Swap.tipAt := by
  intro z e
  obtain ⟨l,f⟩ := mem_sdiff.mp e
  refine mem_sdiff.mpr ⟨?_,?_⟩
  · have t := l
    rw [s.plane_eq] at l
    obtain ⟨i,g,rfl⟩ := mem_image.mp l
    by_cases m : p i
    · exact v.present i g m
    have u : Release.removed h i → back h i := by
      intro w
      exact not_not.mp fun k =>
        f (mem_image_of_mem old (mem_filter.mpr
          ⟨mem_filter.mpr ⟨g,w⟩,fun b => b.elim k m⟩))
    have d : s.band i.2 := by
      by_contra n
      rcases (u (.inl n)).2 with a|a
      · exact n a.1.1.1
      exact n a.1.1
    exact plane_only (Endcap.present h v.background (grid_mem.mp g).1 d (fun b => u (.inr b))) t
  intro t
  obtain ⟨i,_,rfl⟩ := mem_image.mp t
  exact moved_not s (Fund.diag i) l

theorem reward (c : credit (Profile.segment a n s.len) B ≤
    10*gain 6 (Profile.segment a n s.len) + 176280) :
    Swap.Reward h (joint h p) (4*I.card) := by
  refine ⟨B \ I.image Swap.tipAt,?_,v.stations,?_⟩
  · have g := v.volume_gain
    unfold credit at *
    omega
  intro i f
  obtain ⟨e,t⟩ := mem_filter.mp f
  have y : ¬back h i := fun a => t (.inl a)
  have x := Swap.distinct v.ready (mem_filter.mpr ⟨e,y⟩)
  obtain ⟨l,g,w,d⟩ := mem_filter.mp e
  have b := Endcap.displaced_at h v.background (grid_mem.mp l).1 (inner_ok g) w y d
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨outside b (fun _ q => t (.inr q)),x⟩,moved_not _ _⟩

end Keeps

end Relay
end
end HP3D.Lower.Patch
