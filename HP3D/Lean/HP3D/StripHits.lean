module

public import HP3D.StripStencil

/-! A masked overlap in each direction counts distinct bonds. Adding the opposite orientation also remains a lower bound. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

def overlap (a b d : ℕ) := (a &&& innerGrid) &&& (b >>> d)

def forward (a b : ℕ) := (offsets.map fun d => countBits 48 (overlap a b d)).sum
def touched (a b : ℕ) := forward a b + forward b a

noncomputable section

def hit (d i : ℕ) := (atSite i,atSite (d+i))
def targets (a b d : ℕ) := (support (overlap a b d)).image (hit d)
def strikes (a b : ℕ) := offsets.toFinset.biUnion (targets a b)

variable {a b d e i j : ℕ} {u : Bond}

theorem site_inj : Function.Injective atSite :=
  fun _ _ h => inj (site_injective h)

theorem hit_inj (h : hit d i = hit e j) : i=j ∧ d=e := by
  have := site_inj (congrArg Prod.fst h)
  have := site_inj (congrArg Prod.snd h)
  omega

theorem struck (h : u ∈ strikes a b) :
    u ∈ bonds (marks a) (marks b) ∧ ∃ i j, i<j ∧ u=(atSite i,atSite j) := by
  obtain ⟨d,f,g⟩ := mem_biUnion.mp h
  obtain ⟨i,v,rfl⟩ := mem_image.mp g
  have k := List.mem_toFinset.mp f
  rw [in_support,overlap,Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,
    Bool.and_eq_true,Bool.and_eq_true] at v
  have m : 0<d := (show ∀ d ∈ offsets, 0<d by decide) d k
  exact ⟨bond_mem.mpr ⟨at_mark.mpr v.1.1,at_mark.mpr v.2,offset_adj v.1.2 k⟩,
    i,d+i,by omega,rfl⟩

theorem forward_bound (a b : ℕ) : forward a b ≤ (strikes a b).card := by
  have ds : Set.PairwiseDisjoint (↑offsets.toFinset) (targets a b) := by
    intro d _ e _ ne
    apply disjoint_left.mpr
    intro v m n
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨j,_,h⟩ := mem_image.mp n
    exact ne (hit_inj h.symm).2
  rw [strikes,card_biUnion ds,forward,← List.sum_toFinset _ (show offsets.Nodup by decide)]
  apply sum_le_sum
  intro d _
  rw [targets,card_image_of_injective _ (show Function.Injective (hit d)
    from fun _ _ h => (hit_inj h).1)]
  exact count_bound ..

theorem touched_le (a b : ℕ) : touched a b ≤ links (marks a) (marks b) := by
  have s : strikes a b ∪ (strikes b a).image Prod.swap ⊆ bonds (marks a) (marks b) := by
    intro x h
    rcases mem_union.mp h with v|v
    · exact (struck v).1
    obtain ⟨⟨i,j⟩,t,rfl⟩ := mem_image.mp v
    obtain ⟨l,r,k⟩ := bond_mem.mp (struck t).1
    exact bond_mem.mpr ⟨r,l,adj_symm k⟩
  have d : Disjoint (strikes a b) ((strikes b a).image Prod.swap) := by
    apply disjoint_left.mpr
    intro x i j
    obtain ⟨y,t,rfl⟩ := mem_image.mp j
    obtain ⟨u,v,h,rfl⟩ := (struck t).2
    obtain ⟨p,q,g,e⟩ := (struck i).2
    have a : v=p := site_inj (congrArg Prod.fst e)
    have b : u=q := site_inj (congrArg Prod.snd e)
    omega
  have f := card_le_card s
  rw [card_union_of_disjoint d,card_image_of_injective _ Prod.swap_injective,bonds_card] at f
  exact (add_le_add (forward_bound ..) (forward_bound ..)).trans f

end
end Detour

end HP3D.Profile.Runs.Strip
