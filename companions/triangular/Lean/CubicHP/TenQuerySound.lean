module

public import CubicHP.TenQuery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-! Local soundness for arbitrary edge and vertex tables, with a shared deterministic decoder. -/
@[expose] public section
namespace CubicHP.LongCode

open Mix
variable {B : Type} [Fintype B] [DecidableEq B] (o : Order B)

theorem endpoint {f : Proof (Pair B)} {x : Pair B} {η : ℚ}
    (w : Proof B) (π : Pair B → B)
    (small : 100*η < 1) (ok : Stable f (atPoint x) η) (low : link f w π ≤ η) :
    decode o w = π x := by
  have a := mean_mono fun p => ok.read (p ∘ π) (w p)
  simp only [avg_add,mean_const,cost_symm _ (w _)] at a
  change distance w (atPoint (π x)) ≤ 2*η + link f w π at a
  exact unique o _ _ (by linarith)

theorem sound (r : Word (Pair B)) (f : Proof (Pair B)) (u v : Proof B)
    (small : 100*loss r f u v < 1) :
    r (decode o u,decode o v) = 1 := by
  obtain ⟨a,b,c,d,e⟩ := bounds r f u v
  obtain ⟨x,h,ok⟩ := select r small a b c
  rw [endpoint o u _ small ok d,endpoint o v _ small ok e]
  exact h

theorem charge (r : Word (Pair B)) (f : Proof (Pair B)) (u v : Proof B) :
    cost (r (decode o u,decode o v)) 1 ≤ 100*loss r f u v := by
  by_cases h : 100*loss r f u v < 1
  · rw [sound o r f u v h,self]
    have nn (s) : 0 ≤ miss (check r f u v s) := by unfold miss; split <;> norm_num
    exact mul_nonneg (by norm_num) (le_avg nn)
  · exact le_trans (by unfold cost; split <;> norm_num) (le_of_not_gt h)

end CubicHP.LongCode
