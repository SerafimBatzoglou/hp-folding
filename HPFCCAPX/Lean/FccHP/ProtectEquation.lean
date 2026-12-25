module

public import FccHP.Specialize
public import Mathlib.Tactic.FieldSimp

/-! Finite linear equations with explicitly enumerated coordinates.
After each row operation materialize the entire new coefficient vector. -/
@[expose] public section
namespace FccHP.Protect
namespace Linear
variable {K I : Type} [Field K]

structure Row (K I : Type) where
  coeff : I → K
  rhs : K

@[noinline] def tab {α β : Type} {n : ℕ} (index : Fin n ≃ α) (f : α → β) : _root_.Vector β n :=
  _root_.Vector.ofFn (fun i => f (index i))

def fetch {α β : Type} {n : ℕ} (index : Fin n ≃ α) (a : _root_.Vector β n) (x : α) :=
  a.get (index.symm x)

@[simp] theorem tab_eq {α β : Type} {n : ℕ} (index : Fin n ≃ α) (f : α → β) :
    fetch index (tab index f) = f := by
  funext x
  simp [fetch,tab,_root_.Vector.get]
  exact congrArg f (index.apply_symm_apply x)

variable [Fintype I] {n : ℕ} {x : I → K} {a b : Row K I} {i : I}

def plug (a : Row K I) (x : I → K) := ∑ j, a.coeff j*x j

def Holds (a : Row K I) (x : I → K) := plug a x = a.rhs

def eliminate (index : Fin n ≃ I) (a : Row K I) (i : I) (b : Row K I) : Row K I :=
  let t := b.coeff i / a.coeff i
  let data := tab index (fun j => b.coeff j - t*a.coeff j)
  ⟨fetch index data,b.rhs - t*a.rhs⟩

theorem eliminate_plug (index : Fin n ≃ I) (a : Row K I) (i : I) (b : Row K I) (x : I → K) :
    plug (eliminate index a i b) x = plug b x - b.coeff i / a.coeff i * plug a x := by
  simp only [plug,eliminate,tab_eq,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]

theorem eliminate_iff (index : Fin n ≃ I) (ha : Holds a x) (i : I) (b : Row K I) :
    Holds (eliminate index a i b) x ↔ Holds b x := by
  unfold Holds at *
  rw [eliminate_plug,ha]
  exact sub_left_inj

omit [Fintype I] in
theorem eliminate_zero (index : Fin n ≃ I) (ha : a.coeff i ≠ 0) (b : Row K I) :
    (eliminate index a i b).coeff i = 0 := by
  simp [eliminate,ha]

end Linear

end FccHP.Protect
