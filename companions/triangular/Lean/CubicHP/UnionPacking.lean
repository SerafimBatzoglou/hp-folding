module

public import CubicHP.UnionTriangle

/-! Packings assemble and restrict without changing the total
    number of triangles. In particular the losses add exactly. -/
@[expose] public section
namespace CubicHP.Threshold.Bundle
variable {I : Type} {n : I → ℕ} {g : ℕ} (B : Bundle I n g)

variable [Fintype I] (p : ∀ i, Finset (EdgeTriple (n i)))

def assemble := Finset.univ.biUnion fun i => (p i).image (B.lift i)

theorem mem_assemble {t : EdgeTriple g} :
    t ∈ B.assemble p ↔ ∃ i s, s ∈ p i ∧ B.lift i s = t := by simp [assemble]

theorem assembled (h : ∀ i, (B.graph i).Packing (p i)) :
    B.union.Packing (B.assemble p) := by
  constructor
  · intro t ht
    obtain ⟨i,s,a,rfl⟩ := (B.mem_assemble p).mp ht
    exact (B.local_triangle i s).mpr ((h i).valid _ a)
  all_goals
    intro t ht u hu
    obtain ⟨i,s,a,rfl⟩ := (B.mem_assemble p).mp ht
    obtain ⟨j,w,b,rfl⟩ := (B.mem_assemble p).mp hu
    simp only [lift]
    intro e
    obtain rfl := B.edge_index e
    apply congrArg (B.lift i)
  · exact (h i).ac a b (B.edge_inj _ e)
  · exact (h i).ab a b (B.edge_inj _ e)
  · exact (h i).bc a b (B.edge_inj _ e)

theorem assemble_card : (B.assemble p).card = ∑ i, (p i).card := by
  unfold assemble
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun i _ => Finset.card_image_of_injective _ (B.lift_inj i))
  · intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro t a b
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨w,_,e⟩ := Finset.mem_image.mp b
    exact ne (B.edge_index (congrArg Prod.fst e.symm))

theorem unpack {u : Finset (EdgeTriple g)} (h : B.union.Packing u) :
    B.assemble (B.restrict u) = u := by
  ext t
  rw [B.mem_assemble]
  constructor
  · rintro ⟨i,s,m,rfl⟩
    exact B.mem_restrict.mp m
  · intro m
    obtain ⟨i,s,rfl⟩ := B.locate (h.valid _ m)
    exact ⟨i,s,B.mem_restrict.mpr m,rfl⟩

theorem sum_loss (size : ∑ i, n i = g) {u : Finset (EdgeTriple g)} (h : B.union.Packing u) :
    ∑ i, (n i - (B.restrict u i).card) = g - u.card := by
  have eq := B.assemble_card (B.restrict u)
  rw [B.unpack h] at eq
  rw [Finset.sum_tsub_distrib Finset.univ (f := n) (g := fun i => (B.restrict u i).card)
    (fun i _ => (B.local_packing h i).bound),size,eq]

end CubicHP.Threshold.Bundle
