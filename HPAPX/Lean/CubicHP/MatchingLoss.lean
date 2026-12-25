module

public import CubicHP.Matching

/-! A charge to the first part alone improves the matching loss
    to four per missing triangle. Count incidences to bound graph size. -/
@[expose] public section
namespace CubicHP.Patch
variable {p n : ℕ} (S : System p n)

variable {S} {C : Covered S} {P : Pack p n}

theorem matching_loss (h : (graph C).Packing P) :
    n - (selected S P).card ≤ 4*(count p n 27 - P.card) := by
  let A := (selected S P ∪ damaged C P).image (fun t => S t 0)
  let B := Finset.univ \ A
  have inj : Function.Injective (token n p) := by
    intro x y e
    have eq : (Sum.inr (0,x,0) : Obj p n 27) = .inr (0,y,0) := number.injective e
    exact (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj eq)).2).1
  have sub : B.image (token n p) ⊆ missing P .ac := by
    intro i hi
    obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hit =>
      (Finset.mem_sdiff.mp m).2 (covered_token h x hit)⟩
  have bd := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,missing_card h] at bd
  have total : B.card = n - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have size : A.card ≤ (selected S P).card + (damaged C P).card :=
    Finset.card_image_le.trans (Finset.card_union_le _ _)
  have := damage_bound h
  omega

theorem system_size (deg : Bounded S) : p ≤ 6*n := by
  let occ (x : Fin n) := Finset.univ.filter (fun t => S t 0 = x)
  have sub : Finset.univ ⊆ Finset.univ.biUnion occ := by
    intro t ht
    exact Finset.mem_biUnion.mpr ⟨S t 0,Finset.mem_univ _,Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
  have bd := ((Finset.card_le_card sub).trans Finset.card_biUnion_le).trans
    (Finset.sum_le_sum (g := fun _ => 6) (fun i _ => deg 0 i))
  rw [Finset.card_univ,Fintype.card_fin,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id] at bd
  omega

theorem graph_size (deg : Bounded S) : count p n 27 ≤ 168*n := by
  have := system_size deg
  unfold count
  omega

end CubicHP.Patch
