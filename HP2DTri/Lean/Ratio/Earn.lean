module
public import Ratio.Paint
public import Ratio.Halo

/-! An H insertion earns one new geometric edge per distinct known
neighbor. The new H must be fresh in the entire old H set. -/
@[expose] public section
namespace Ratio
open Finset

theorem inside_grows {X : Finset Site} {x : Site} (fresh : x ∉ X) :
    (inside X).card + 2 * (link X x).card ≤ (inside (insert x X)).card := by
  let F := (link X x).image (Prod.mk x)
  let B := (link X x).image (fun d => (x+d,-d))
  have fcard : F.card = (link X x).card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have bcard : B.card = (link X x).card :=
    card_image_of_injective _ (fun _ _ h => add_left_cancel (congrArg Prod.fst h))
  have fm {z : Dart} (h : z ∈ F) : z.1 = x := by
    obtain ⟨_,_,rfl⟩ := mem_image.mp h
    rfl
  have bm {z : Dart} (h : z ∈ B) : z.1 ∈ X ∧ z.1 + z.2 = x := by
    obtain ⟨d,m,rfl⟩ := mem_image.mp h
    exact ⟨(mem_link.mp m).2,by simp⟩
  have dis : Disjoint F B := by
    refine disjoint_left.mpr fun z h k => fresh ?_
    rw [← fm h]
    exact (bm k).1
  have sep : Disjoint (inside X) (F ∪ B) := by
    refine disjoint_left.mpr fun z h k => fresh ?_
    obtain ⟨m,t⟩ := mem_filter.mp h
    rcases mem_union.mp k with g|g
    · exact fm g ▸ (mem_product.mp m).1
    · exact (bm g).2 ▸ t
  have sub : inside X ∪ (F ∪ B) ⊆ inside (insert x X) := by
    intro z h
    rcases mem_union.mp h with m|m
    · obtain ⟨a,b⟩ := mem_filter.mp m
      obtain ⟨u,v⟩ := mem_product.mp a
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem u,v⟩,mem_insert_of_mem b⟩
    rcases mem_union.mp m with t|t
    · obtain ⟨d,g,rfl⟩ := mem_image.mp t
      obtain ⟨u,v⟩ := mem_link.mp g
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_self ..,u⟩,mem_insert_of_mem v⟩
    · obtain ⟨d,g,rfl⟩ := mem_image.mp t
      obtain ⟨u,v⟩ := mem_link.mp g
      have neg := (show ∀ s ∈ dirs, -s ∈ dirs by decide +kernel) d u
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem v,neg⟩,by simp⟩
  have := card_le_card sub
  rw [card_union_of_disjoint sep,card_union_of_disjoint dis,fcard,bcard] at this
  omega

def hits (known : Finset Site) (q : Site) := (known.filter (Adj q)).card

theorem remember_credit {known X : Finset Site} {p q : Site}
    (real : ∀ x ∈ known, p+x ∈ X) (fresh : p+q ∉ X) :
    (inside X).card + 2 * hits known q ≤ (inside (insert (p+q) X)).card := by
  have le : hits known q ≤ (link X (p+q)).card := by
    apply card_le_card_of_injOn (fun x => x-q)
    · intro x m
      obtain ⟨a,b⟩ := mem_filter.mp m
      exact mem_link.mpr ⟨b,by rw [add_assoc,add_sub_cancel]; exact real _ a⟩
    · exact fun _ _ _ _ h => sub_left_inj.mp h
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 le) _).trans (inside_grows fresh)

end Ratio
