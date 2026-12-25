module

public import CubicHP.SolveLocator

/-! Solve E(a)P(a) = N(a) at all points for the d coefficients
    of P. This avoids calling a polynomial division implementation. -/
@[expose] public section
namespace CubicHP.Witness
open Polynomial Clause Constraint

variable {F : Type} [Field F] [DecidableEq F] {q d e : ℕ}

def productRow (x : Col d e → F) (a : F) : Linear.Row (Fin d) F :=
  let scale := a^e + evaluate (loc x) a
  ⟨fun i => scale * a^i.val,evaluate (num x) a⟩

def coeffs (points : Fin q ≃ F) (x : Col d e → F) : Linear.Table (Fin d) F :=
  Linear.solution (Equiv.refl _) (List.ofFn (fun i => productRow x (points i)))

theorem product_iff (x : Col d e → F) (a : F) (v : Fin d → F) :
    Linear.Holds (productRow x a) v ↔
      (leading (loc x)*ofFn d v).eval a = (ofFn (d+e) (num x)).eval a := by
  simp only [Linear.Holds,Linear.value,productRow,eval_mul,leading,eval_add,eval_pow,eval_X,
    ← evaluate_eq, evaluate, Finset.mul_sum, mul_assoc]

theorem coefficients_fit (points : Fin q ≃ F) (x : Col d e → F) (v : Fin d → F)
    (exactProduct : ofFn (d+e) (num x) = leading (loc x) * ofFn d v) (a : F) :
    (leading (loc x)*ofFn d (coeffs points x).get).eval a = (ofFn (d+e) (num x)).eval a := by
  apply (product_iff ..).mp
  apply Linear.solves (Equiv.refl _) _ v
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact (product_iff ..).mpr (by rw [exactProduct])
  · exact List.mem_ofFn.mpr ⟨points.symm a,by rw [Equiv.apply_symm_apply]⟩

variable [Fintype F]
theorem coefficients_eq (points : Fin q ≃ F) (x : Col d e → F) (v : Fin d → F)
    (pos : 0 < d) (space : d+2*e ≤ Fintype.card F)
    (prod : ofFn (d+e) (num x) = leading (loc x) * ofFn d v) :
    (coeffs points x).get = v := by
  apply injective_ofFn d
  apply mul_left_cancel₀ (leading_shape (loc x)).1.ne_zero
  rw [← prod]
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := id) Function.injective_id
  · exact coefficients_fit points x v prod
  · have low := ofFn_natDegree_lt pos (coeffs points x).get
    have low' := ofFn_natDegree_lt (by omega : 1 ≤ d+e) (num x)
    have eq := (leading_shape (loc x)).2
    have le : (leading (loc x)*ofFn d (coeffs points x).get).natDegree ≤
        (leading (loc x)).natDegree + (ofFn d (coeffs points x).get).natDegree := natDegree_mul_le
    omega

end CubicHP.Witness
