module

public import CubicHP.WalkGame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! The actual walk test covers all agreeing splits. Its rejection probability gives the required moment inequality. -/
@[expose] public section
namespace CubicHP.PortWalk

open Mix LongCode CubicHP.PortWalk.Graph
namespace System
variable {V A B : Type} [Inhabited A] (S : System V A B) {d : ℕ}

theorem pass_cost (y : V → Table A B d) (v : V) (l : Tape A (steps d)) (s : Split d) :
    cost (S.pass v (List.ofFn l) s (y v)
      (y (S.graph.after v (List.ofFn l) s.1.val s.2.val).1)) 1 ≤
    S.rejected y (v,l,index s) := by
  have lt : s.1.val < (List.ofFn l).length := by simp [steps]; omega
  unfold rejected
  simp only [power]
  split
  · rename_i ok
    have t := ok s rfl
    rw [show (index s).val = s.1.val+s.2.val from rfl, S.graph.arrive_split _ _ _ _ lt] at t
    rw [t]
  · rw [show cost 0 1 = 1 from ite_eq_right zero_ne_one]
    unfold cost
    split <;> norm_num

variable [DecidableEq B]
theorem compare (f : Pair B → Bit) (a b u w : B) {z : ℚ} (h : cost (f (a,b)) 1 ≤ z) :
    cost (f (u,w)) 1 * (same a u * same b w) ≤ z * cost (f (u,w)) 1 := by
  have pos := mul_nonneg ((cost_nn _ _).trans h) (cost_nn (f (u,w)) 1)
  by_cases l : a = u
  · by_cases r : b = w
    · subst a b
      rw [same,same,ite_eq_left rfl,ite_eq_left rfl,one_mul,mul_one]
      have m := mul_le_mul_of_nonneg_right h (cost_nn (f (u,w)) 1)
      have q : cost (f (u,w)) 1 * cost (f (u,w)) 1 = cost (f (u,w)) 1 := by
        unfold cost
        split <;> norm_num
      exact q.ge.trans m
    · simpa only [same,ite_eq_right r,mul_zero] using pos
  · simpa only [same,ite_eq_right l,zero_mul,mul_zero] using pos

theorem covers (y : V → Table A B d) (x : V → B) :
    S.graph.Covers (read y) x (S.mark x) (S.rejected y) := by
  intro v l s
  exact compare _ _ _ _ _ (S.pass_cost y v l s)

variable [Fintype A] [Fintype V] [Fintype B] [Nonempty V]

def round (o : Order B) (y : V → Table A B d) := S.graph.label (read y) o d

theorem sound (o : Order B) (mix : S.graph.Mixing) (small : Fintype.card B = 8)
    (y : V → Table A B d) :
    let z := (steps d:ℚ)*S.base.error (S.round o y)
    (z/256)^2 ≤ (S.power d).error y * (9*z+z^2) := by
  have eq (x : V → B) : S.base.error x = mean (density (S.mark x)) := mean_pair (S.mark x)
  simp only [eq]
  exact S.graph.bound (read y) o (S.mark (S.round o y)) (S.rejected y)
    mix small (S.binary _) (S.symmetric _) (S.rejected_binary y) (S.covers y _)

end System

end CubicHP.PortWalk
