module

public import CubicHP.Mask

/-! The low-degree representatives of the successive squares. -/
@[expose] public section
namespace CubicHP.Code
open Polynomial

structure PowerTable (F E A : Type) [Field F] [Field E] (k d : ℕ) where
  φ : F[X] →+* E
  value : A → E
  distinct : Function.Injective value
  poly : A → Fin k → F[X]
  small : ∀ x j, (poly x j).natDegree ≤ d
  power : ∀ x j, φ (poly x j) = value x ^ (2^j.val)

namespace PowerTable
variable {F E A : Type} [Field F] [Field E] {k d q : ℕ} (T : PowerTable F E A k d)

def raw (π : Fin q → F) (x : A × Fin q) : F × (Fin k → F) :=
  (π x.2,fun j => (T.poly x.1 j).eval (π x.2))

noncomputable def input (s : Finset A) (i : Fin s.card) : A := (s.equivFin.symm i).val

noncomputable def table (s : Finset A) : Matrix (Fin s.card) (Fin s.card) F[X] :=
  Matrix.of fun i j => mask k (T.poly (input s i)) j.val

theorem injective (s : Finset A) (le : s.card ≤ 2^k) :
    Function.Injective (T.table s).mulVec := by
  have inj : Function.Injective (input s) :=
    Subtype.val_injective.comp s.equivFin.symm.injective
  apply specialize_injective _ T.φ _ (T.distinct.comp inj)
  intro i j
  rw [table,Matrix.of_apply,map_mask]
  exact mask_powers _ _ _ _ (j.isLt.trans_le le) (T.power _)

theorem degree (s : Finset A) (i j : Fin s.card) :
    (T.table s i j).natDegree ≤ k*d :=
  mask_degree k _ _ (T.small (input s i))

theorem reads [DecidableEq F] (s : Finset A) (π : Fin q → F) :
    Reads ((s ×ˢ Finset.univ).image (T.raw π)) Prod.fst (fun x j => mask k x.2 j.val)
      (T.table s) π := by
  intro i t
  have hin : input s i ∈ s := (s.equivFin.symm i).property
  have mem : (input s i,t) ∈ s ×ˢ Finset.univ :=
    Finset.mem_product.mpr ⟨hin,Finset.mem_univ _⟩
  refine ⟨⟨_,Finset.mem_image_of_mem (T.raw π) mem⟩,rfl,?_⟩
  intro j
  exact (map_mask (Polynomial.evalRingHom (π t)) k (T.poly (input s i)) j.val).symm

theorem image_bound [Fintype F] [DecidableEq F] (s : Finset A) (le : s.card ≤ 2^k)
    {π : Fin q → F} (inj : Function.Injective π) :
    s.card * (q-k*d) ≤ ((s ×ˢ Finset.univ).image (T.raw π)).card :=
  (T.reads s π).count inj (T.injective s le) (T.degree s)

end PowerTable
end CubicHP.Code
