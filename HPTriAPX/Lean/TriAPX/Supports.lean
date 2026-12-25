module
public import TriAPX.Local
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A connected nontrivial H component loses at least six oriented edge
incidences relative to degree four. The proof only needs no isolates. -/
@[expose] public section
namespace TriAPX
open Finset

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

def Sparse (X : Finset Site) : Prop :=
  ∀ x ∈ X, (link X x).card ≤ 4

theorem Sparse.subset {X Y : Finset Site} (h : Sparse Y) (s : X ⊆ Y) :
    Sparse X := fun x hx => (card_le_card (link_mono s x)).trans (h x (s hx))

theorem all_normals {X : Finset Site} (h : X.Nonempty) :
    X.biUnion (fun x => supports (link X x)) = normals := by
  ext u
  constructor
  · intro a
    obtain ⟨x,_,hu⟩ := mem_biUnion.mp a
    exact (mem_filter.mp hu).1
  · intro hu
    obtain ⟨x,hx,top⟩ := exists_max_image X (proj u) h
    refine mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hu,?_⟩⟩
    intro d hd
    have := top _ (mem_link.mp hd).2
    rw [proj_add] at this
    omega

theorem inside_sum (X : Finset Site) :
    (inside X).card ≤ ∑ x ∈ X, (link X x).card := by
  let parts := fun x => (link X x).image (Prod.mk x)
  have sub : inside X ⊆ X.biUnion parts := by
    rintro ⟨x,d⟩ hd
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    obtain ⟨hx,hv⟩ := mem_product.mp h1
    exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨d,mem_link.mpr ⟨hv,h2⟩,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum fun _ _ => card_image_le))

theorem support_bound {X : Finset Site} (ne : X.Nonempty) (sp : Sparse X)
    (active : ∀ x ∈ X, 0 < (link X x).card) :
    (inside X).card + 6 ≤ 4 * X.card := by
  have a := card_biUnion_le (s := X) (t := fun x => supports (link X x))
  rw [all_normals ne, card_normals] at a
  refine (Nat.add_le_add (inside_sum X) a).trans ?_
  rw [← sum_add_distrib]
  have h := sum_le_sum (s := X) (g := fun _ => 4) fun x hx =>
    (link_counts (link X x) (mem_powerset.mpr (link_sub X x)) (active x hx) (sp x hx)).2
  rw [sum_const] at h
  rw [Nat.mul_comm 4]
  exact h

end TriAPX
