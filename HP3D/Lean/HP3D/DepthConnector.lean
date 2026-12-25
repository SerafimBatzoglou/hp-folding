module

public import HP3D.DepthBonds

/-! Retain all internal H residues of an external join as additional sites. Its left endpoint belongs to the run and supplies the first possible HH bond. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


variable {w : Gaps} {s : Set Cell} {x y : Cell} {l k : ℕ}

theorem single (a : Site) : volume {a} = 0 := by
  change links {a} {a} = 0
  simp [links_sum,adj_irrefl]

theorem connector (a : Ends w) (h : Wire s x y (Lower.span w) l) :
    Built w s x y l ∅ {site x} (w.length-positives w) := by
  obtain ⟨v,t,p,g⟩ := h
  have j : ∀ u ∈ inner w v, ∃ i, 0 < i ∧ i < Lower.span w ∧ (core w)[i]? = some .H ∧
      site (v i)=u := by
    intro u r
    obtain ⟨i,z,rfl⟩ := mem_image.mp r
    obtain ⟨d,y,e⟩ := mem_filter.mp z
    exact ⟨i,y,mem_range.mp d,e,rfl⟩
  have f : site x ∉ inner w v := by
    intro r
    obtain ⟨i,m,d,_,z⟩ := j _ r
    have := p _ d.le 0 (by omega) ((site_injective z).trans t.start.symm)
    omega
  refine ⟨inner w v,?_,by simp,f,?_,?_⟩
  · rw [empty_union]
    refine ⟨v,t,p,g,?_⟩
    intro u r
    obtain ⟨i,_,d,e,z⟩ := j u r
    exact ⟨i,d.le,e,z⟩
  · intro r
    obtain ⟨i,_,d,_,z⟩ := j _ r
    have := p _ d.le _ le_rfl ((site_injective z).trans t.finish.symm)
    omega
  have e := Depth.bonds a t p
  rw [volume_union (disjoint_singleton_right.mpr f),single,add_zero] at e
  exact e

theorem Block.connect (b c : Block k) (u z : ℤ) (p : Ends w) :
    Built w (Returns.Face.roof u (u+1) b.last c.first z)
      (pt u b.last z) (pt (u+1) c.first z) 6 ∅ {site (pt u b.last z)}
      (w.length-positives w) :=
  connector p (b.join c u z _ p.long)

end HP3D.Profile.Runs.Depth
