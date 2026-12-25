module

public import FccHP.StackFull

/-! Index the retained visits directly by marker, row and lane.
No disjointness or degree hypothesis remains. -/
@[expose] public section
namespace FccHP.Stack
open Route
variable {w : Word} {f : Fold w} {i j u v u' v' x y z : ℤ}
namespace Grid
variable {G : Grid}

abbrev Key := ℤ × ℤ × ℤ

def part (G : Grid) (k : Key) := G.visit k.1 k.2.1 k.2.2

theorem separated (G : Grid) {a b : Key} (ne : a ≠ b) :
    Disjoint (G.part a).sites (G.part b).sites := by
  apply Finset.disjoint_left.mpr
  intro p s t
  obtain ⟨e,d,c⟩ := G.key_eq s t
  exact ne (Prod.ext e (Prod.ext d c))

def Kept (G : Grid) (f : Fold w) (k : Key) :=
  G.FilledAround f k.1 k.2.1 k.2.2 ∧
  Paired f (G.part k).l (G.part k).a (G.part k).r (G.part k).y (G.part k).z

theorem loss (I : Finset Key) (ok : ∀ k ∈ I, G.Kept f k) :
    f.deficit + 24*(∑ k ∈ I, (G.part k).black.card) ≤ 24*(hs w).card :=
  stripe_loss I G.part (fun k m => (ok k m).1.full) (fun k m => (ok k m).2)
    (fun _ _ _ _ ne => G.separated ne)

theorem cost (I : Finset Key) (ok : ∀ k ∈ I, G.Kept f k) :
    f.deficit ≤ 24*(f.black \ I.biUnion (fun k => (G.part k).black)).card := by
  have sum := loss I ok
  have sub : I.biUnion (fun k => (G.part k).black) ⊆ f.black :=
    Finset.biUnion_subset.mpr (fun k m => (ok k m).1.full.sub)
  have dis : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (G.part a).black (G.part b).black :=
    fun _ _ _ _ ne => (G.separated ne).mono Finset.subset_union_left Finset.subset_union_left
  have eq := Finset.card_sdiff_add_card_eq_card sub
  have cnt : f.black.card = (hs w).card := Finset.card_image_of_injective _ f.unique
  rw [Finset.card_biUnion dis,cnt] at eq
  omega

end Grid
end FccHP.Stack
