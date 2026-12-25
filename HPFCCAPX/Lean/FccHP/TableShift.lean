module

public import FccHP.TableDecode

/-! Querying an arbitrary mask through a random translation costs two uniform errors. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {A : Type} [Fintype A] [DecidableEq A]

abbrev Answers (A : Type) := (A → Bit) → Bit
def eval (i : A) : Answers A := fun x => x i
def shift (f : Answers A) (u : A → Bit) (b : Bit) :=
  avg (fun z => err (f (z+u)) (f z + b))

theorem shift_cost (f : Answers A) (i : A) (u : A → Bit) (b : Bit) :
    err (u i) b ≤ 2*error f i + shift f u b := by
  let d := fun z : A → Bit => err (z i) (f z)
  have p (z : A → Bit) :
      err (u i) b ≤ d (z+u) + (err (f (z+u)) (f z + b) + d z) := by
    have a := err_triangle ((z+u) i) (f (z+u)) (z i+b)
    rw [Pi.add_apply,same_shift] at a
    have c := err_triangle (f (z+u)) (f z + b) (z i+b)
    rw [same_shift',err_comm (f z) (z i)] at c
    exact a.trans (add_le_add le_rfl c)
  have s := avg_le p
  have eq : avg (fun z => d (z+u)) = avg d := avg_equiv (Equiv.addRight u) d
  rw [avg_const,avg_add,avg_add,eq] at s
  change err (u i) b ≤ 2*avg d + _
  unfold shift
  linarith

theorem shift_exact (i : A) (u : A → Bit) : shift (eval i) u (u i) = 0 := by
  simp [eval,shift,err,avg_const]

theorem shift_read (d : A) {f : Answers A} (p : Pass f) {u : A → Bit} {b : Bit}
    (h : shift f u b < 1/64) : u (decode d f) = b := by
  have a := shift_cost f (decode d f) u b
  by_contra bad
  rw [show err _ _ = 1 from ite_eq_right bad] at a
  linarith [decode_ok d p]

end FccHP.Table
