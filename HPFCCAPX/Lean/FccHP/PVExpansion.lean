module

public import FccHP.PowerRep

/-! The exact expansion inequality on every set of binary inputs.
The numbering of field elements and the packing of the output
tuple can be chosen independently. -/
@[expose] public section
namespace FccHP.Coding
open Polynomial Matrix
variable {K E : Type} [Field K] [Field E] {a t d k : ℕ}
variable {u : ℕ} {P : K[X]}
variable [Fintype K] {q : ℕ} {τ : Type} [DecidableEq τ]

noncomputable def tuple (P : K[X]) (k : ℕ) (number : Fin q ≃ K)
    (x : Seven.Bits u × Fin q) :=
  evaluate (fun i : Fin k => powerRep P x.1 i.val) (number x.2)

theorem pv_image [DecidableEq K]
    (monic : P.Monic) (irr : Irreducible P) (deg : P.natDegree = u) (pos : 0 < u)
    (number : Fin q ≃ K) (A : Finset (Seven.Bits u)) (size : A.card ≤ 2^k) :
    A.card * (q-k*(u-1)) ≤ ((ports A (Fin q)).image (tuple P k number)).card := by
  let _ : Fact (Irreducible P) := ⟨irr⟩
  let e : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let x : Fin A.card → Seven.Bits u := fun i => (e i).val
  have xi : Function.Injective x := Subtype.val_injective.comp e.injective
  let p := fun i (j : Fin k) => powerRep P (x i) j.val
  let S := (ports A (Fin q)).image (tuple P k number)
  have hits (i : Fin A.card) (y : K) : evaluate (p i) y ∈ S := by
    apply Finset.mem_image.mpr
    refine ⟨(x i,number.symm y),Finset.mem_product.mpr ⟨(e i).property,Finset.mem_univ _⟩,?_⟩
    simp only [tuple,Equiv.apply_symm_apply]
    rfl
  have count := pv_count S p hits (AdjoinRoot.mk P)
    (fun i => AdjoinRoot.mk P (input K (x i))) ((distinct_residues monic deg pos).comp xi)
    (fun _ _ => powerRep_mod monic _ _) (fun _ _ => powerRep_bound monic deg pos _ _) size
  rw [← Fintype.card_congr number,Fintype.card_fin] at count
  exact count

theorem pv_expands (monic : P.Monic) (irr : Irreducible P) (deg : P.natDegree = u)
    (pos : 0 < u) (number : Fin q ≃ K) (pack : K × (Fin k → K) → τ)
    (one : Function.Injective pack) {n : ℕ} (le : k*(u-1)*n ≤ q) :
    Expands (pack ∘ tuple (u := u) P k number) (2^k) n := by
  classical
  refine Expands.of_loss (loss := k*(u-1)) ?_ (by rw [Fintype.card_fin]; exact le)
  intro A size
  rw [Fintype.card_fin,← Finset.image_image,Finset.card_image_of_injective _ one]
  exact pv_image monic irr deg pos number A size

end FccHP.Coding
