module
public import TriAPX.Supports

/-! Grow a connected finite set from a singleton. A new site of degree d
adds at most 4-d sites to the closed one-step neighborhood. -/
@[expose] public section
namespace TriAPX
open Finset

def around (x : Site) : Finset Site := dirs.image (x + ·)

@[simp] theorem mem_around {x y : Site} : y ∈ around x ↔ Adj x y := by
  constructor
  · intro h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    simpa only [Adj,add_sub_cancel_left] using hd
  · intro h
    exact mem_image.mpr ⟨y-x,h,add_sub_cancel ..⟩

theorem around_card (x : Site) : (around x).card = 6 :=
  (card_image_of_injective _ (add_right_injective x)).trans card_dirs

def halo (X : Finset Site) : Finset Site := X ∪ X.biUnion around

theorem subset_halo (X : Finset Site) : X ⊆ halo X :=
  subset_union_left

theorem halo_adj {X : Finset Site} {x y : Site} (hx : x ∈ X) (h : Adj x y) :
    y ∈ halo X :=
  mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_around.mpr h⟩)

theorem inside_insert (X : Finset Site) (x : Site) :
    (inside (insert x X)).card ≤ (inside X).card + 2 * (link X x).card := by
  let out := (link X x).image (Prod.mk x)
  let back := (link X x).image (fun d => (x+d,-d))
  have sub : inside (insert x X) ⊆ inside X ∪ (out ∪ back) := by
    rintro ⟨a,d⟩ h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨ha,hd⟩ := mem_product.mp h₁
    change a ∈ insert x X at ha
    change d ∈ dirs at hd
    change a+d ∈ insert x X at h₂
    have adj : Adj a (a+d) := by simpa only [Adj,add_sub_cancel_left] using hd
    rcases mem_insert.mp ha with rfl|hOld
    · have m := (mem_insert.mp h₂).resolve_left adj.ne.symm
      exact mem_union_right _ (mem_union_left _
        (mem_image.mpr ⟨d,mem_link.mpr ⟨hd,m⟩,rfl⟩))
    rcases mem_insert.mp h₂ with rfl|h₂
    · have hn : -d ∈ dirs := by
        have := adj.symm
        simpa only [Adj, sub_add_cancel_left] using this
      exact mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨-d, mem_link.mpr ⟨hn,by simpa only [add_neg_cancel_right] using hOld⟩, by simp⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hOld,hd⟩,h₂⟩)
  have c : out.card ≤ (link X x).card := card_image_le
  have b : back.card ≤ (link X x).card := card_image_le
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le out back
  omega

theorem halo_insert {X : Finset Site} {x : Site} (pos : 0 < (link X x).card)
    (bound : (link X x).card ≤ 4) :
    (halo (insert x X)).card + (link X x).card ≤ (halo X).card + 4 := by
  have h := (link_counts _ (mem_powerset.mpr (link_sub X x)) pos bound).1
  have hh : x ∈ halo X := by
    obtain ⟨d,hd⟩ := card_pos.mp pos
    obtain ⟨hv,hx⟩ := mem_link.mp hd
    exact halo_adj hx (Adj.symm (by simpa only [Adj, add_sub_cancel_left] using hv))
  have sub : halo (insert x X) ⊆ halo X ∪ around x := by
    intro y hy
    rcases mem_union.mp hy with hy|hy
    · rcases mem_insert.mp hy with rfl|hy
      · exact mem_union_left _ hh
      exact mem_union_left _ (subset_halo _ hy)
    obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp hy
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_union_right _ hzy
    exact mem_union_left _ (halo_adj hz (mem_around.mp hzy))
  let seen := link X x ∪ shared (link X x)
  have dis : Disjoint (link X x) (shared (link X x)) := by
    exact disjoint_left.mpr fun _ hd hs => (mem_sdiff.mp (mem_filter.mp hs).1).2 hd
  have c : (seen.image (x+·)).card = (link X x).card + (shared (link X x)).card :=
    (card_image_of_injective _ (add_right_injective x)).trans (card_union_of_disjoint dis)
  have ov : seen.image (x+·) ⊆ halo X ∩ around x := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    refine mem_inter.mpr ⟨?_,mem_image.mpr ⟨v,?_,rfl⟩⟩
    · rcases mem_union.mp hv with hv|hv
      · exact subset_halo X (mem_link.mp hv).2
      obtain ⟨_,d,hd,adj⟩ := mem_filter.mp hv
      exact halo_adj (mem_link.mp hd).2 (by simpa only [Adj, add_sub_add_left_eq_sub] using adj)
    · rcases mem_union.mp hv with hv|hv
      · exact link_sub _ _ hv
      exact (mem_sdiff.mp (mem_filter.mp hv).1).1
  have := card_le_card ov
  have := card_le_card sub
  have := card_union_add_card_inter (halo X) (around x)
  have := around_card x
  omega

end TriAPX
