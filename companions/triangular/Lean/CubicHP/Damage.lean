module

public import CubicHP.Intact

/-! Each missing internal edge can damage only its own gadget.
    Count the three edge types separately. -/
@[expose] public section
namespace CubicHP.Patch
variable {p n : ℕ} (S : System p n)

variable {S}
def missing (P : Pack p n) (c : Cut) := Finset.univ \ P.image (ref c)
def damaged (C : Covered S) (P : Pack p n) :=
  cuts.biUnion fun c => (missing P c).image (fun e => (whereIs C e).1)

variable {C : Covered S} {P : Pack p n}

theorem missing_card (h : (graph C).Packing P) (c : Cut) :
    (missing P c).card = count p n 27 - P.card := by
  rw [missing,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ,Fintype.card_fin,Finset.card_image_of_injOn (unique h c)]

theorem damage_bound (h : (graph C).Packing P) :
    (damaged C P).card ≤ 3*(count p n 27 - P.card) := by
  unfold damaged
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum (g := fun _ => count p n 27 - P.card)
    (fun i _ => Finset.card_image_le.trans (missing_card h i).le)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,show cuts.card = 3 by decide]

theorem intact {t : Fin p} (ok : t ∉ damaged C P) : Intact S P t := by
  intro c i hi
  by_contra bad
  have m : edge S t i ∈ missing P c :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,bad⟩
  have eq := ((edge_key S (lookup C (edge S t i)).symm).2 hi).symm
  exact ok (Finset.mem_biUnion.mpr ⟨c,mem_cuts _,Finset.mem_image.mpr ⟨_,m,eq⟩⟩)

end CubicHP.Patch
