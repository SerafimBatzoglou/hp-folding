module

public import HP3D.Forced

/-! Combine two sets of unordered claims and one set of ordered claims. -/
@[expose] public section
namespace HP3D.Lower
open Grid FccHP Finset Profile
open scoped Classical
noncomputable section

variable {A B C : Finset Bond} {S : Finset Site}

def Separate (A B : Finset Bond) := ∀ e ∈ A, e ∉ B ∧ e.swap ∉ B

theorem Separate.disjoint (h : Separate A B) : Disjoint A B :=
  disjoint_left.mpr fun _ u => (h _ u).1

theorem Separate.combine (h : Separate A C) (g : Separate B C) : Separate (A ∪ B) C := by
  intro e l
  exact (mem_union.mp l).elim (h _) (g _)

theorem Directed.join (p : Directed A S) (q : Directed B S) (h : Separate A B) :
    Directed (A ∪ B) S := by
  refine ⟨union_subset p.edges q.edges,?_⟩
  intro e u v
  rcases mem_union.mp u with l|l <;> rcases mem_union.mp v with r|r
  · exact p.once _ l r
  · exact (h _ l).2 r
  · exact (h _ r).2 (by simpa)
  exact q.once _ l r

theorem Directed.with_extra (p : Directed A S) (q : B ⊆ bonds S S) (h : Separate A B) :
    2*A.card + B.card ≤ volume S := by
  have v : A.image Prod.swap ⊆ bonds S S := by
    intro _ u
    obtain ⟨⟨x,y⟩,e,rfl⟩ := mem_image.mp u
    obtain ⟨a,b,c⟩ := bond_mem.mp (p.edges e)
    exact bond_mem.mpr ⟨b,a,adj_symm c⟩
  have l : Disjoint A (A.image Prod.swap) := by
    apply disjoint_left.mpr
    intro e i j
    obtain ⟨z,k,rfl⟩ := mem_image.mp j
    exact p.once _ k i
  have f : Disjoint (A ∪ A.image Prod.swap) B := by
    apply disjoint_left.mpr
    intro e u
    rcases mem_union.mp u with j|j
    · exact (h _ j).1
    obtain ⟨z,k,rfl⟩ := mem_image.mp j
    exact (h _ k).2
  have := card_le_card (union_subset (union_subset p.edges v) q)
  rw [card_union_of_disjoint f,card_union_of_disjoint l,
    card_image_of_injective _ Prod.swap_injective,bonds_card] at this
  rw [two_mul]
  exact this

def edgeClaims (I : Finset Slide.Ix) (f g : Slide.Ix → Site) := I.image fun i => (f i,g i)

theorem count_claims (I : Finset Slide.Ix) {f : Slide.Ix → Site} (g : Slide.Ix → Site)
    (e : Function.Injective f) : (edgeClaims I f g).card = I.card :=
  card_image_of_injective _ (fun _ _ z => e (congrArg Prod.fst z))

theorem separate_claims {I J : Finset Slide.Ix} {f g u v : Slide.Ix → Site}
    (e : ∀ i ∈ I, ∀ j ∈ J, (f i = u j → g i ≠ v j) ∧ (g i = u j → f i ≠ v j)) :
    Separate (edgeClaims I f g) (edgeClaims J u v) := by
  intro _ a
  obtain ⟨i,s,rfl⟩ := mem_image.mp a
  constructor <;> intro b <;> obtain ⟨j,t,p⟩ := mem_image.mp b
  · exact (e i s j t).1 (congrArg Prod.fst p.symm) (congrArg Prod.snd p.symm)
  exact (e i s j t).2 (congrArg Prod.fst p.symm) (congrArg Prod.snd p.symm)

end
end HP3D.Lower
