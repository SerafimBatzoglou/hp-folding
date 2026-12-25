module

public import FccHP.BinaryMask

/-! A sufficient condition for the exact symbol count. Each
column of the generator lists low-degree representatives of
successive powers of one extension-field element. -/
@[expose] public section
namespace FccHP.Coding
open Polynomial Matrix
variable {K E : Type} [Field K] [Field E] {a t d k : ℕ}

variable [Fintype K] {ι : Type}

noncomputable def evaluate (p : Fin k → K[X]) (y : K) : K × (Fin k → K) :=
  (y,fun i => eval y (p i))

theorem pv_count (S : Finset (K × (Fin k → K))) (p : Fin a → Fin k → K[X])
    (hits : ∀ i y, evaluate (p i) y ∈ S)
    (φ : K[X] →+* E) (v : Fin a → E) (inj : Function.Injective v)
    (reduce : ∀ i j, φ (p i j) = v i ^ (2^j.val))
    (low : ∀ i j, (p i j).natDegree ≤ d) (size : a ≤ 2^k) :
    a * (Fintype.card K - k*d) ≤ S.card := by
  let M : Matrix (Fin a) (Fin a) K[X] := Matrix.of (fun i j => mask k (p i) j.val)
  have det : Function.Injective M.mulVec := by
    apply polynomial_matrix_injective M φ v inj
    intro i j
    change φ (mask k (p i) j.val) = _
    simp only [map_mask,reduce]
    exact mask_power (v i) _ (j.isLt.trans_le size)
  refine output_count det (fun i j => mask_degree (p i) (low i) j.val)
    S (fun i y => evaluate (p i) y) hits Prod.fst (fun u j => mask k u.2 j.val)
    (fun _ _ => rfl) ?_
  intro i y j
  exact (map_mask (evalRingHom y) (p i) j.val).symm

end FccHP.Coding
