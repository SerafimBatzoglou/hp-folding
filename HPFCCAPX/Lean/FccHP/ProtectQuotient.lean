module

public import FccHP.ProtectIdentity

/-! Compute the exact quotient via a second linear solve at all field
points. This avoids a noncomputable polynomial division in the executable. -/
@[expose] public section
namespace FccHP.Protect
open Polynomial Coding
variable {K : Type} [Field K] {q t e : ℕ} {f : Fin t → K}
  {number : Fin q ≃ K} {y : Fin q → K}

def quotient_row (s : Answer K t e) (z : K) : Linear.Row K (Fin t) :=
  ⟨fun j => value (den s) z * z^j.val,value (num s) z⟩

def quotient_system (number : Fin q ≃ K) (s : Answer K t e) :=
  List.ofFn (fun i => quotient_row s (number i))

theorem quotient_iff {s : Answer K t e} :
    Linear.Solution (quotient_system number s) f ↔
    ∀ i, value (num s) (number i) = value f (number i) * value (den s) (number i) := by
  have h (z : K) : Linear.Holds (quotient_row s z) f ↔
      value (num s) z = value f z * value (den s) z := by
    rw [Linear.Holds,Linear.plug,quotient_row]
    simp only [mul_assoc,← Finset.mul_sum]
    rw [mul_comm (value f z),eq_comm]
    rfl
  constructor
  · exact fun u i => (h _).mp (u _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  intro u r m
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
  exact (h _).mpr (u i)

theorem quotient_correct {s : Answer K t e} (pos : 0 < t) (space : t+e ≤ q) :
    Linear.Solution (quotient_system number s) f ↔
    coefficients (num s) = coefficients f * coefficients (den s) := by
  rw [quotient_iff]
  constructor
  · intro eq
    apply sub_eq_zero.mp
    apply agrees_on (number := number) (A := Finset.univ)
      ((diff_low pos s f).trans_le (by rwa [Finset.card_univ,Fintype.card_fin]))
    intro i _
    rw [eval_sub,eval_mul,← value_eq,← value_eq,← value_eq,eq,sub_self]
  intro eq i
  rw [value_eq,value_eq,value_eq,eq,eval_mul]

end FccHP.Protect
