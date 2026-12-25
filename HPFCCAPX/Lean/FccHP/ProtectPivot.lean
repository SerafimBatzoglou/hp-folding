module

public import FccHP.ProtectEquation

/-! Correct the pivot coordinate. All eliminated equations are
unaffected since their pivot coefficients are zero. -/
@[expose] public section
namespace FccHP.Protect
namespace Linear
variable {K I : Type} [Field K]

variable [Fintype I] [DecidableEq I] {n : ℕ} {x : I → K} {a b : Row K I} {i : I}

def adjust (index : Fin n ≃ I) (i : I) (x : I → K) (d : K) :=
  fetch index (tab index (fun j => x j + if j = i then d else 0))

theorem plug_adjust (index : Fin n ≃ I) (b : Row K I) (i : I) (x : I → K) (d : K) :
    plug b (adjust index i x d) = plug b x + b.coeff i * d := by
  simp [plug,adjust,mul_add,Finset.sum_add_distrib]

def repair (index : Fin n ≃ I) (a : Row K I) (i : I) (x : I → K) :=
  adjust index i x ((a.rhs - plug a x)/a.coeff i)

theorem repaired (index : Fin n ≃ I) (ha : a.coeff i ≠ 0) (x : I → K) :
    Holds a (repair index a i x) := by
  rw [Holds,repair,plug_adjust,mul_div_cancel₀ _ ha,add_sub_cancel]

theorem retained (index : Fin n ≃ I) (ha : a.coeff i ≠ 0)
    (ok : Holds (eliminate index a i b) x) : Holds b (repair index a i x) := by
  apply (eliminate_iff index (repaired index ha x) i b).mp
  unfold Holds repair
  rw [plug_adjust,eliminate_zero index ha,zero_mul,add_zero]
  exact ok

end Linear

end FccHP.Protect
