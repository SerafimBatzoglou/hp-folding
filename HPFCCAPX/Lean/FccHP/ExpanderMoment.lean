module

public import FccHP.ExpanderLines
public import Mathlib.LinearAlgebra.Vandermonde

/-! Any eight distinct points of the moment curve span. A function fixed
by their line averages is invariant under every translation. -/
@[expose] public section
namespace FccHP.Expander
variable {K : Type} [Field K] [Fintype K]

abbrev Space (K : Type) := Fin 8 → K
def direction (a : K) : Space K := fun j => a^j.val

omit [Fintype K] in
theorem span_eight {a : Fin 8 → K} (h : Function.Injective a) (x : Space K) :
    ∃ t : Fin 8 → K, x = ∑ i, t i • direction (a i) := by
  have u : IsUnit (Matrix.vandermonde a) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (Matrix.det_vandermonde_ne_zero_iff.mpr h))
  obtain ⟨t,e⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr u x
  exact ⟨t,e.symm.trans (Matrix.vecMul_eq_sum _ _)⟩

theorem moment_constant {A : Finset K} {f : Space K → ℚ} (h : 7 < A.card)
    (fix : (directions K direction).Fixed A f) (x : Space K) : f x = f 0 := by
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 8) (β := ↥A) (by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact h)
  let a := fun i => (b i).val
  have inj : Function.Injective a := fun _ _ e => b.injective (Subtype.ext e)
  obtain ⟨t,rfl⟩ := span_eight inj x
  have inv (i : Fin 8) (y : Space K) : f (y+t i • direction (a i)) = f y := by
    have r : line K (direction (a i)) f = f := fix _ (b i).property
    simpa only [r] using line_move K (direction (a i)) f y (t i)
  suffices ∀ s : Finset (Fin 8), f (∑ i ∈ s, t i • direction (a i)) = f 0 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm,inv,ih]

theorem moment_rigid : (directions K (direction (K := K))).Rigid 7 := by
  intro A h f m fix
  have e : f = fun _ => f 0 := funext (moment_constant h fix)
  rw [e,avg_const] at m
  rw [e,m]
  exact (avg_const _).trans (by norm_num)

end FccHP.Expander
