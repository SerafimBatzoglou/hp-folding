module

public import HP3D.SideEdges

/-! Preserve every earlier H report except the tips being replaced. The three neighbors avoid all original holes, so no exchange can claim a side tip. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Flank

variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {b : Chart} {f : Flags} {q : Token}

variable {h : r+s.len ≤ a.length} {J I : Finset Ix} {B : Finset Site}

structure Ready (h : r+s.len ≤ a.length) (b : Chart) (z : Ix) : Prop where
  place : Place s z
  deleted : z ∈ Release.losses h
  near : ∀ y ∈ neighbors z, y ∉ Release.holes h
  pair : ∃ i : ℕ, (s.frame z.1).port i = z.2 ∧ Can s b z.1 i

variable (u : ∀ z ∈ J, Ready h b z)
include u

theorem permitted : Permits s b (Swap.jobs s J) := by
  rintro k i ⟨x,m,v⟩
  obtain ⟨j,p,d⟩ := (u _ m).pair
  have := same_port (v.trans p.symm)
  rwa [show i=j by omega]

theorem tips (p : Release.pays s (chart s b (Swap.jobs s J)) B) : J.image apex ⊆ B := by
  intro y g
  obtain ⟨z,m,rfl⟩ := mem_image.mp g
  obtain ⟨i,e,d⟩ := (u z m).pair
  have t : Swap.jobs s J z.1 i := ⟨z.2,m,e⟩
  apply p z.1 d.valid i d.index.le
  rw [chart,ite_eq_left t,Job.report]
  exact mem_union_right _ (mem_singleton.mpr (place_tip (u z m).place e).symm)

theorem claims (p : Release.pays s (chart s b (Swap.jobs s J)) B) :
    Release.pays s b (B ∪ J.image moved) := by
  intro k g i d
  refine Subset.trans ?_ (union_subset_union (p k g i d) (Subset.refl (J.image moved)))
  by_cases e : Swap.jobs s J k i
  · rw [chart,ite_eq_left e]
    have t : site (knob (color k) (pathAt s k i+(1,0))) ∈ J.image moved := by
      obtain ⟨x,m,y⟩ := e
      exact mem_image.mpr ⟨(k,x),m,by simp [moved,displaced,later,knob,pathAt,axis_plus (face k),y]⟩
    rcases (permitted u k i e).pair with a|a <;> simp [a,Job.report,Duo.more,t]
  rw [chart,ite_eq_right e]
  split
  next a => rw [a.1,Job.report,Job.report]; exact subset_union_left
  exact subset_union_left

theorem distant (v : ∀ z ∈ I, Swap.Ready h z)
    (d : I ⊆ Release.losses h) : Disjoint (J.image apex) (I.image Swap.tipAt) := by
  rw [disjoint_left]
  intro x g f
  obtain ⟨j,t,rfl⟩ := mem_image.mp g
  obtain ⟨i,a,e⟩ := mem_image.mp f
  have y : old i = upper (near j) := by
    rw [← Fund.diag_eq (v _ a).inner,show Fund.diag i = near j from moved_inj e]
  exact (u j t).near _ (by rw [y]; simp [neighbors]) (mem_image_of_mem old (d a))

end Flank
end
end HP3D.Lower.Patch
