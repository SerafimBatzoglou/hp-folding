module

public import CubicHP.StackClock

/-! Bounded folds derive their stop flag by reading the unary countdown. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial
variable {U R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ} {a : U → ℕ → Tape}

theorem Fast.fold (count : Count k x n) (base : Fast k x (fun u => a u 0))
    (space : RangeBound k x n a) (next : Advance k x n a) :
    Fast k x (fun u => a u (n u)) := by
  let s := fun u => clock (x u) (n u) (a u)
  have start : Fast k x (fun u => s u 0) := by
    apply ((Fast.refl k x).pair ((Fast.const k x []).pair (Fast.pair count base))).congr
    intro u
    simp [s,clock]
  have size : RangeBound k x n s := by
    intro r
    obtain ⟨P,le⟩ := count.bound r
    obtain ⟨Q,b⟩ := space r
    refine ⟨C 2 * X + C 2 * P + Q + C 3,fun u h j hj => ?_⟩
    simp only [s,clock_size _ _ _ hj,eval_add,eval_mul,eval_X,eval_C]
    have := b u h j hj
    have := le u h
    omega
  apply (Fast.iterate start count.bound size (clock_step next)).congr
  intro u
  simp [s,clock]

namespace Advance

variable (k x n a)

theorem source : Fast (fun v : Visit n => k v.1) (fun v => argument x a v.1 v.2.val)
    (fun v => x v.1) := (Fast.refl _ _).first

theorem index : Count (fun v : Visit n => k v.1) (fun v => argument x a v.1 v.2.val)
    (fun v => v.2.val) := (Fast.refl _ _).second.first

theorem state : Fast (fun v : Visit n => k v.1) (fun v => argument x a v.1 v.2.val)
    (fun v => a v.1 v.2.val) := (Fast.refl _ _).second.second

end Advance

end CubicHP.Machine.Stack
