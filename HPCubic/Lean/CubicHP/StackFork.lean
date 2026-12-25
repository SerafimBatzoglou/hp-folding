module

public import CubicHP.StackSwap

/-! Use a shared input twice, preserving both answers in the source pair encoding. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial

def fork (p q : Code) := save ;;ₛ p ;;ₛ exchange ;;ₛ q ;;ₛ collect

theorem Acts.fork {p q : Code} {x y z : Tape} {i j : ℕ} (a : Acts p x y i) (b : Acts q x z j) :
    Acts (Stack.fork p q) x (pairBits y z) (26*x.length+14*i+j+31) := by
  intro f
  obtain ⟨t,ht,h⟩ := a (pairBits x f)
  obtain ⟨s,hs,g⟩ := b (pairBits y f)
  have w := (save_run x f).seq (h.seq ((exchange_run x y f).seq (g.seq (collect_run y z f))))
  exact ⟨_,by have := a.size; omega,w⟩

theorem Fast.pair {U R : Type} {k : U → R} {x y z : U → Tape}
    (a : Fast k x y) (b : Fast k x z) : Fast k x (fun u => pairBits (y u) (z u)) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,g⟩ := b
  refine ⟨fork p q,fun r => ?_⟩
  obtain ⟨P,c⟩ := h r
  obtain ⟨Q,d⟩ := g r
  refine ⟨C 26 * X + C 14 * P + Q + C 31,fun u e => ?_⟩
  simp only [eval_add,eval_mul,eval_C,eval_X]
  exact (c u e).fork (d u e)

end CubicHP.Machine.Stack
