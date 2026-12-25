module

public import FccHP.TableMajority

/-! Random derivatives at any fixed input are nearly constant if the
additivity test usually succeeds on random pairs. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {X : Type} [Fintype X] [AddCommGroup X]

def diff (f : X → Bit) (x y : X) := f (x+y)-f y
def correct (f : X → Bit) (x : X) := majority (diff f x)
def fault (f : X → Bit) (x y : X) := err (f (x+y)) (f x+f y)
def defect (f : X → Bit) := avg (fun x => avg (fault f x))

omit [Fintype X] in
theorem shift_ineq (f : X → Bit) (x y z : X) :
    err (diff f x (y+z)) (diff f x y) ≤ fault f (x+y) z + fault f y z := by
  have eq : f (x+y+z) = f (x+y)+f z → f (y+z) = f y+f z →
      diff f x (y+z) = diff f x y := by
    intro p q
    simp [diff,← add_assoc,p,q]
  unfold fault err
  split_ifs <;> norm_num
  tauto

theorem invariant (f : X → Bit) (x y : X) :
    avg (fun z => err (diff f x z) (diff f x y)) ≤
      avg (fault f (x+y)) + avg (fault f y) := by
  rw [← avg_equiv (Equiv.addLeft y),← avg_add]
  exact avg_le (fun z => shift_ineq f x y z)

theorem correction (f : X → Bit) (x : X) :
    cost (diff f x) (correct f x) ≤ 2*defect f := by
  apply (disagreement (diff f x)).trans
  apply (avg_le (invariant f x)).trans_eq
  rw [avg_add,two_mul]
  exact congrArg (· + defect f) (avg_equiv (Equiv.addLeft x) (fun t => avg (fault f t)))

theorem distance (f : X → Bit) :
    avg (fun x => err (correct f x) (f x)) ≤ 2*defect f := by
  rw [defect,← avg_scale]
  apply avg_le
  intro x
  apply (compare (diff f x) _).trans_eq
  simp only [cost,diff,err,sub_eq_iff_eq_add]
  rfl

end FccHP.Table
