module

public import CubicHP.BitCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-! Agreement of the masked reads of a Boolean table. -/
@[expose] public section
namespace CubicHP.LongCode

open Mix
variable {X : Type} [Fintype X] [DecidableEq X] (f : Proof X)

def diff (h x : Word X) := f (x+h)+f x
def err (x y : Word X) := cost (f x+f y) (f (x+y))
def addError := mean fun x => mean (err f x)

omit [Fintype X] [DecidableEq X] in
theorem both (h x y : Word X) : cost (diff f h x) (diff f h y) ≤
    err f (x+h) (y+h) + err f x y := by
  have eq (a b c d : Bit) : cost (a+b) (c+d) = cost (a+c) (b+d) := by
    have known : ∀ a b c d : Bit, a+b=c+d ↔ a+c=b+d := by decide
    simp only [cost,known a b c d]
  have same : x+h+(y+h) = x+y := by
    ext i
    simp only [Pi.add_apply]
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
  rw [diff,diff,eq,err,err,same,cost_symm (f x + f y)]
  exact triangle _ _ _

theorem average_shift (u : Word X → Word X → ℚ) (h : Word X) :
    (mean fun x => mean (fun y => u (x+h) (y+h))) = mean fun x => mean (u x) := by
  have eq (v : Word X → ℚ) : mean (fun y => v (y+h)) = mean v :=
    mean_perm (Equiv.addRight h) _
  simp only [eq]
  exact eq (fun x => mean (u x))

theorem correction (h : Word X) :
    ∃ b : Bit, (mean fun x => cost (diff f h x) b) ≤ 2 * addError f := by
  obtain ⟨y,hy⟩ := min_avg (fun y => mean fun x => cost (diff f h x) (diff f h y))
  refine ⟨diff f h y,hy.trans ?_⟩
  rw [avg_flip (fun y x => cost (diff f h x) (diff f h y))]
  have a := mean_mono fun x => mean_mono (fun z => both f h x z)
  refine a.trans_eq ?_
  simp only [avg_add,average_shift,addError,two_mul]

end CubicHP.LongCode
