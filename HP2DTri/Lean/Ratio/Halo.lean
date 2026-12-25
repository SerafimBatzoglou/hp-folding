module
public import Ratio.Score
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The finite link of a site. Local neighborhood estimates for unrestricted H sets.
Adapted from the TriAPX link, halo and cluster lemmas. -/
@[expose] public section
namespace Ratio
open Finset

/-- Unoccupied neighbors already adjacent to an occupied neighbor. -/
def sharedDirs (D : Finset Site) : Finset Site :=
  (dirs \ D).filter fun v => ∃ d ∈ D, Adj d v

set_option maxHeartbeats 2000000 in
theorem link_counts : ∀ D ∈ dirs.powerset, 0 < D.card → D.card ≤ 4 →
    2 ≤ (sharedDirs D).card := by decide +kernel

def link (X : Finset Site) (x : Site) : Finset Site :=
  dirs.filter (fun d => x+d ∈ X)

@[simp] theorem mem_link {X : Finset Site} {x d : Site} :
    d ∈ link X x ↔ d ∈ dirs ∧ x+d ∈ X := mem_filter

theorem link_sub (X : Finset Site) (x : Site) : link X x ⊆ dirs :=
  filter_subset ..

theorem link_mono {X Y : Finset Site} (h : X ⊆ Y) (x : Site) :
    link X x ⊆ link Y x := by
  intro d hd
  exact mem_link.mpr ⟨(mem_link.mp hd).1, h (mem_link.mp hd).2⟩

theorem link_pos {X : Finset Site} {x y : Site} (hy : y ∈ X) (h : Adj x y) :
    0 < (link X x).card := by
  exact card_pos.mpr ⟨y-x,mem_link.mpr ⟨h, by simpa only [add_sub_cancel] using hy⟩⟩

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
  have h := (link_counts _ (mem_powerset.mpr (link_sub X x)) pos bound)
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
  let seen := link X x ∪ sharedDirs (link X x)
  have dis : Disjoint (link X x) (sharedDirs (link X x)) := by
    exact disjoint_left.mpr fun _ hd hs => (mem_sdiff.mp (mem_filter.mp hs).1).2 hd
  have c : (seen.image (x+·)).card = (link X x).card + (sharedDirs (link X x)).card :=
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

structure Joined (X : Finset Site) : Prop where
  ne : X.Nonempty
  cross : ∀ Y ⊆ X, Y.Nonempty → Y ≠ X →
    ∃ x ∈ X, x ∉ Y ∧ ∃ y ∈ Y, Adj x y

theorem inside_singleton (x : Site) : inside {x} = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨a,d⟩ h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  obtain ⟨ha,hd⟩ := mem_product.mp h₁
  have e : a+d = x := mem_singleton.mp h₂
  have g : a = x := mem_singleton.mp ha
  exact (show Adj a (a+d) by simpa only [Adj, add_sub_cancel_left] using hd).ne (g.trans e.symm)

theorem halo_singleton (x : Site) : (halo {x}).card ≤ 7 := by
  rw [halo, singleton_biUnion]
  simpa only [card_singleton,around_card] using card_union_le ({x} : Finset Site) (around x)

def weight (X : Finset Site) : ℕ := (inside X).card + 2*(halo X).card

theorem weight_step {Y : Finset Site} {x y : Site} (h : y ∈ Y) (a : Adj x y)
    (d : (link Y x).card ≤ 4) : weight (insert x Y) ≤ weight Y + 8 := by
  have := halo_insert (link_pos h a) d
  have := inside_insert Y x
  unfold weight
  omega

variable {X : Finset Site}

variable {Y : Finset Site}

def ClosedIn (Y X : Finset Site) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, Adj x y → x ∈ Y

theorem inside_split (s : Y ⊆ X) (c : ClosedIn Y X) :
    inside X = inside Y ∪ inside (X \ Y) := by
  ext ⟨x,d⟩
  simp only [inside,mem_union,mem_filter,mem_product,mem_sdiff]
  constructor
  · rintro ⟨⟨hx,hd⟩,hy⟩
    have a : Adj x (x+d) := by simpa only [Adj,add_sub_cancel_left] using hd
    by_cases h : x ∈ Y
    · exact .inl ⟨⟨h,hd⟩, c _ hy _ h a.symm⟩
    exact .inr ⟨⟨⟨hx,h⟩,hd⟩,hy,fun e => h (c _ hx _ e a)⟩
  · rintro (⟨⟨hx,hd⟩,hy⟩|⟨⟨⟨hx,_⟩,hd⟩,hy,_⟩)
    · exact ⟨⟨s hx,hd⟩,s hy⟩
    exact ⟨⟨hx,hd⟩,hy⟩

theorem inside_card_split (s : Y ⊆ X) (c : ClosedIn Y X) :
    (inside X).card = (inside Y).card + (inside (X \ Y)).card := by
  rw [inside_split s c]
  apply card_union_of_disjoint
  refine disjoint_left.mpr ?_
  rintro ⟨x,d⟩ a b
  exact (mem_sdiff.mp (mem_product.mp (mem_filter.mp b).1).1).2
    (mem_product.mp (mem_filter.mp a).1).1

end Ratio
