module

public import CubicHP.LineAverage

/-! Translate by any vector using a basis of moment-curve directions.
    A balanced function fixed by all those line averages is zero. -/
@[expose] public section
namespace CubicHP.Mix

variable {F : Type} [Field F] [Fintype F] {m : ℕ}

theorem span (a : Fin m → F) (inj : Function.Injective a) (x : Space F m) :
    ∃ b : Fin m → F, x = ∑ i, shift (a i) (b i) := by
  have det := Matrix.det_vandermonde_ne_zero_iff.mpr inj
  have nz : (Matrix.vandermonde a).transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact det
  obtain ⟨b,eq⟩ := Finite.surjective_of_injective
    (Matrix.mulVec_injective_of_det_ne_zero nz) x
  refine ⟨b,?_⟩
  rw [← eq]
  funext j
  rw [Finset.sum_apply]
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.vandermonde_apply,shift,mul_comm]

theorem constant (a : Fin m → F) (inj : Function.Injective a) (f : Space F m → ℚ)
    (fixes : ∀ i, walk (line (a i)) f = f) (x y : Space F m) : f y = f x := by
  obtain ⟨b,eq⟩ := span a inj (y-x)
  have trans (i : Fin m) (z : Space F m) : f (z+shift (a i) (b i)) = f z := by
    have t := invariant (a i) (b i) f z
    rw [fixes] at t
    exact t
  have sum (S : Finset (Fin m)) : f (x + ∑ i ∈ S, shift (a i) (b i)) = f x := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,add_comm (shift (a i) (b i)),← add_assoc,trans,ih]
  have t := sum Finset.univ
  rwa [← eq,add_sub_cancel] at t

theorem few_directions (m : ℕ) [DecidableEq (Space F (m+1) → ℚ)]
    (f : Space F (m+1) → ℚ) (bal : balanced f) (nz : f ≠ 0) :
    (fixed (fun a : F => walk (line a)) f).card ≤ m := by
  let S := fixed (fun a : F => walk (line a)) f
  by_contra! large
  have le : Fintype.card (Fin (m+1)) ≤ Fintype.card ↥S := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact large
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  let a := fun j => (e j).val
  have inj : Function.Injective a := fun _ _ h => e.injective (Subtype.ext h)
  have fix (i) : walk (line (a i)) f = f := (Finset.mem_filter.mp (e i).property).2
  apply nz
  funext x
  have eq : (fun _ : Space F (m+1) => f x) = f :=
    funext fun y => (constant a inj f fix x y).symm
  have t := mean_const (V := Space F (m+1)) (f x)
  rw [eq,mean,show ∑ i, f i = 0 from bal,zero_div] at t
  exact t.symm

end CubicHP.Mix
