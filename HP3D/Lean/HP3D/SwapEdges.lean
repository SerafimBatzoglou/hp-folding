module

public import HP3D.SwapLegal

/-! Count the two new edges at each swap via an injective set of tips. Remove these tips before using any earlier ledger. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
namespace Swap
variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {x u : ℤ} {t : Tier} {q : Token}

open Fund
variable {I : Finset Ix} {B : Finset Site} {z : Ix}

def tipAt (z : Ix) := moved (diag z)

theorem diag_inj (v : ∀ z ∈ I, s.interior z) : Set.InjOn tipAt I := by
  intro i u j t e
  apply old_inj
  rw [← diag_eq (v _ u),← diag_eq (v _ t),moved_inj e]

theorem alongside (g : s.interior z) :
    retained (diag z) = old (nextZ z) ∧ old (diag z) ≠ old (nextZ z) := by
  obtain ⟨_,_,c,_⟩ := s.target_ok (active_ok g)
  have b := (before_inner g).1.1
  have w : 0 ≤ earlier z.1 z.2 := by omega
  constructor
  · simp only [retained,Fund.diag,later,old,nextZ,station,Int.toNat_of_nonneg w,c]
    simp [earlier]
  intro e
  have p := congrArg Prod.snd (old_inj e)
  change (earlier z.1 z.2).toNat = z.2 at p
  have := side_ne (face z.1)
  unfold earlier at *; omega

theorem previous (z : Ix) : Adj (moved z) (old z) := by
  have e := prev_entry (later z.1 z.2) (level z.1) (face z.1)
  rw [later,sub_add_cancel] at e
  exact e.symm

theorem count_edges (v : ∀ z ∈ I, s.interior z) (b : I.image tipAt ⊆ B)
    (n : ∀ z ∈ I, old (diag z) ∈ B ∧ old (nextZ z) ∈ B) :
    volume (B \ I.image tipAt) + 4*I.card ≤ volume B := by
  let E := I.image tipAt
  have p (x : Ix) (e : old x ∈ B) : old x ∈ B \ E := by
    apply mem_sdiff.mpr
    refine ⟨e,?_⟩
    intro h
    obtain ⟨i,g,u⟩ := mem_image.mp h
    have a := site_injective u
    have d : 3*color (diag i).1-1 = color x.1 := congrFun a 1
    have := face (diag i).1
    have := face x.1
    omega
  have t : 2*I.card ≤ Lower.links E (B \ E) := by
    unfold Lower.links E
    rw [sum_image (diag_inj v)]
    calc
      _ = ∑ _ ∈ I, 2 := by simp [mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun i u => ?_
        obtain ⟨m,k⟩ := alongside (v i u)
        have g : Adj (tipAt i) (old (nextZ i)) := m ▸ regular (diag i)
        have y : {old (diag i),old (nextZ i)} ⊆ FccHP.star (tipAt i) ∩ (B \ E) := by
          simp only [insert_subset_iff,singleton_subset_iff,mem_inter,mem_star]
          exact ⟨⟨previous _,p _ (n i u).1⟩,g,p _ (n i u).2⟩
        simpa [k] using card_le_card y
  have h : Disjoint E (B \ E) := disjoint_sdiff_self_right
  have u := volume_union h
  rw [union_sdiff_of_subset b] at u
  change volume (B \ E) + _ ≤ _
  omega

end Swap
end
end HP3D.Lower.Patch
