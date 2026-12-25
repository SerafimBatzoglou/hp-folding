module

public import HP3D.StripIndex

/-! Certify local H payments by lists of distinct adjacent donor sites. The donor indices are offset by one level so the lower virtual bar is addressable. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

def lower (i : ℕ) := point i - pt 0 0 1
def supporter (i : ℕ) := site (lower i)

def eligible (p : Panel) (i : ℕ) : Bool :=
  (decide (429 ≤ i) && p.E.testBit (i-429)) ||
  (decide (16 ≤ i%429) && decide (i%429 ≤ 18) && decide (i/429 ≤ p.n+1))

def confirms (p : Panel) (j : ℕ) (l : List ℕ) : Bool :=
  decide l.Nodup && l.all (fun i => eligible p i && adjacent (point j) (lower i))

variable {i j : ℕ} {p : Panel} {l : List ℕ}

theorem supporter_inj : Function.Injective supporter :=
  fun _ _ h => inj (sub_left_inj.mp (site_injective h))

theorem is_donor (h : eligible p i = true) : supporter i ∈ p.bank := by
  simp only [eligible,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨a,b⟩|⟨⟨a,b⟩,c⟩
  · apply mem_union_left
    apply marked.mpr
    refine ⟨_,b,congrArg site ?_⟩
    apply extCell <;> simp only [lower,point,Pi.sub_apply,px,py,pz] <;> omega
  apply mem_union_right
  apply pad_mem.mpr
  simp [lower,point]
  omega

theorem confirmed (h : confirms p j l = true) :
    l.length ≤ links {atSite j} p.bank := by
  simp only [confirms,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have a : l.toFinset.image supporter ⊆ star (atSite j) ∩ p.bank := by
    intro y e
    obtain ⟨i,d,rfl⟩ := mem_image.mp e
    obtain ⟨v,w⟩ := h.2 _ (List.mem_toFinset.mp d)
    exact mem_inter.mpr ⟨mem_star.mpr (adj_iff.mp w),is_donor v⟩
  have t := card_le_card a
  rw [card_image_of_injective _ supporter_inj,List.toFinset_card_of_nodup h.1] at t
  simpa only [links,sum_singleton] using t

end Detour

end HP3D.Profile.Runs.Strip
