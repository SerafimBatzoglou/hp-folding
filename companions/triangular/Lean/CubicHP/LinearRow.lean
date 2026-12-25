module

public import CubicHP.BinaryBlocks
import Mathlib.Tactic.Ring.Basic

/-! An elementary elimination step. Materialize the new row in
    an array so reading a coefficient does not expand a recursion tree. -/
@[expose] public section
namespace CubicHP.Linear

structure Row (V F : Type) where
  a : V → F
  b : F

variable {V F : Type} {n : ℕ} (order : V ≃ Fin n)
structure Table (V F : Type) where
  get : V → F

/-- Return a structure so the compiler computes the array before
    returning, even when the lookup function is partially applied. -/
@[noinline] def store (f : V → F) : Table V F :=
  let data := Array.ofFn fun i => f (order.symm i)
  ⟨fun j => data[(order j).val]'(by simp [data])⟩

theorem store_eq (f : V → F) : (store order f).get = f := by
  funext j
  simp [store]

variable [Field F] (p r : Row V F) (i : V)
def reduce : Row V F :=
  ⟨(store order fun j => p.a i*r.a j - r.a i*p.a j).get,p.a i*r.b - r.a i*p.b⟩

theorem vanish : (reduce order p r i).a i = 0 := by
  simp [reduce,store_eq,mul_comm]

variable [Fintype V]
def value (x : V → F) := ∑ j, r.a j * x j
def Holds (x : V → F) := value r x = r.b

theorem reduced (x : V → F) : value (reduce order p r i) x =
    p.a i*value r x - r.a i*value p x := by
  simp only [value,reduce,store_eq,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem reduce_holds {x : V → F} (hp : Holds p x) (hr : Holds r x) :
    Holds (reduce order p r i) x := by
  rw [Holds,reduced,show value r x = r.b from hr,show value p x = p.b from hp]
  rfl

theorem recover {x : V → F} (nz : p.a i ≠ 0) (hp : Holds p x)
    (h : Holds (reduce order p r i) x) : Holds r x := by
  rw [Holds,reduced,show value p x = p.b from hp] at h
  exact mul_left_cancel₀ nz (sub_left_inj.mp h)

variable [DecidableEq V]
def adjust (x : V → F) : V → F :=
  let d := (p.b-value p x)/p.a i
  fun j => x j + if j = i then d else 0

theorem adjusted (x : V → F) :
    value r (adjust p i x) = value r x + r.a i*((p.b-value p x)/p.a i) := by
  simp [value,adjust,mul_add,Finset.sum_add_distrib,mul_ite]

theorem pivot_ok (x : V → F) (nz : p.a i ≠ 0) : Holds p (adjust p i x) := by
  rw [Holds,adjusted,mul_div_cancel₀ _ nz]
  exact add_sub_cancel _ _

theorem stable {x : V → F} (z : r.a i = 0) (h : Holds r x) : Holds r (adjust p i x) := by
  rw [Holds,adjusted,z,zero_mul,add_zero]
  exact h

end CubicHP.Linear
