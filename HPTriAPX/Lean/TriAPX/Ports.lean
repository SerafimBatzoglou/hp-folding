module
public import TriAPX.Cluster

/-! A bound for an arbitrary set of H sites, each with two external
covalent neighbors. The sites themselves may be in many components. -/
@[expose] public section
namespace TriAPX
open Finset

abbrev Ports := Site → Finset Site

structure External (P : Ports) (X : Finset Site) : Prop where
  count : ∀ x ∈ X, (P x).card = 2
  outside : ∀ x ∈ X, P x ⊆ around x \ X

variable {P : Ports} {X Y : Finset Site}

theorem External.subset (p : External P X) (s : Y ⊆ X) : External P Y where
  count x hx := p.count x (s hx)
  outside x hx y hy := by
    obtain ⟨a,b⟩ := mem_sdiff.mp (p.outside x (s hx) hy)
    exact mem_sdiff.mpr ⟨a,fun h => b (s h)⟩

theorem External.sparse (p : External P X) : Sparse X := by
  intro x hx
  have sub : P x ∪ (link X x).image (x+·) ⊆ around x := by
    intro y hy
    rcases mem_union.mp hy with h|h
    · exact (mem_sdiff.mp (p.outside x hx h)).1
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨d,link_sub _ _ hd,rfl⟩
  have dis : Disjoint (P x) ((link X x).image (x+·)) := by
    refine disjoint_left.mpr ?_
    intro y hy h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact (mem_sdiff.mp (p.outside x hx hy)).2 (mem_link.mp hd).2
  have h := card_le_card sub
  rw [card_union_of_disjoint dis,p.count x hx,card_image_of_injective _
    (add_right_injective x),around_card] at h
  omega

theorem External.halo (p : External P X) :
    X.card + (X.biUnion P).card ≤ (TriAPX.halo X).card := by
  have d : Disjoint X (X.biUnion P) := by
    refine disjoint_left.mpr ?_
    intro y hy h
    obtain ⟨x,hx,hp⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp (p.outside x hx hp)).2 hy
  rw [← card_union_of_disjoint d]
  apply card_le_card
  intro y hy
  rcases mem_union.mp hy with h|h
  · exact subset_halo _ h
  obtain ⟨x,hx,hp⟩ := mem_biUnion.mp h
  exact halo_adj hx (mem_around.mp (mem_sdiff.mp (p.outside x hx hp)).1)

theorem Joined.budget (c : Joined X) (p : External P X) :
    (inside X).card + (X.biUnion P).card ≤ 5 * X.card := by
  by_cases big : 1 < X.card
  · have := c.combined p.sparse big
    have := p.halo
    omega
  have pos := card_pos.mpr c.ne
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show X.card = 1 by omega)
  rw [inside_singleton, card_empty, singleton_biUnion, p.count x (mem_singleton_self x),
    card_singleton]
  decide

theorem Joined.rigid_counts (c : Joined X) (p : External P X)
    (eq : (inside X).card + (X.biUnion P).card = 5 * X.card) :
    (inside X).card + 6 = 4 * X.card ∧ (X.biUnion P).card = X.card + 6 ∧
      (halo X).card = X.card + (X.biUnion P).card := by
  have big : 1 < X.card := by
    by_contra h
    have pos := card_pos.mpr c.ne
    obtain ⟨x,rfl⟩ := card_eq_one.mp (show X.card = 1 by omega)
    rw [inside_singleton, card_empty, singleton_biUnion, p.count x (mem_singleton_self x),
      card_singleton] at eq
    omega
  have := c.combined p.sparse big
  have := p.halo
  have := c.tight p.sparse big (by omega)
  omega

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

theorem External.budget (p : External P X) :
    (inside X).card + (X.biUnion P).card ≤ 5 * X.card := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases ne : X.Nonempty
    · by_cases c : Joined X
      · exact c.budget p
      have notCross : ¬∀ Y ⊆ X, Y.Nonempty → Y ≠ X →
          ∃ x ∈ X, x ∉ Y ∧ ∃ y ∈ Y, Adj x y := fun e => c ⟨ne,e⟩
      obtain ⟨Y,h⟩ := not_forall.mp notCross
      obtain ⟨s,h⟩ := not_imp.mp h
      obtain ⟨ny,h⟩ := not_imp.mp h
      obtain ⟨neq,h⟩ := not_imp.mp h
      have closed : ClosedIn Y X := by
        intro x hx y hy a
        by_contra hn
        exact h ⟨x,hx,hn,y,hy,a⟩
      have y := ih Y (Finset.ssubset_iff_subset_ne.mpr ⟨s,neq⟩) (p.subset s)
      have z := ih _ (sdiff_ssubset s ny) (p.subset sdiff_subset)
      have u : X.biUnion P = Y.biUnion P ∪ (X \ Y).biUnion P := by
        rw [← union_biUnion,union_sdiff_of_subset s]
      rw [inside_card_split s closed,u]
      have := card_union_le (Y.biUnion P) ((X \ Y).biUnion P)
      have := card_sdiff_add_card_eq_card s
      omega
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp [inside]

end TriAPX
