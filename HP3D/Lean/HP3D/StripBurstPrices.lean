module

public import HP3D.StripBurstTransfer

/-! Check every stored earning against the shape book, including the side and exit conditions. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

namespace Rate

def line (s b : Shape) (p q x : Bool) (j v : ℕ) : Bool :=
  let w := digit 20 v (col q j)
  if w=0 then true else
    decide (p=(!q) ∧ s.field j ≠ 255 ∧ (128 ≤ s.field j → x=true) ∧
      w ≤ 524288 + 200*(b.base+s.field j%128))

def lines (s : Shape) (p q x : Bool) (v : ℕ) : ℕ → List Shape → Bool
  | _,[] => true
  | n,b::l => line s b p q x n v && lines s p q x v (n+1) l

def test (t : Bool → List Shape) (s : Shape) (p x : Bool) (v : ℕ) :=
  check 20 350 v && covers 20 350 (fill 20 350 600000) v &&
    lines s p false x v 0 (t false) && lines s p true x v 0 (t true)

variable {s b : Shape} {p q x : Bool} {n j v : ℕ} {l : List Shape}

theorem read (c : lines s p q x v n l) (e : l[j]?=some b) :
    Permitted s b p q x (n+j) (digit 20 v (col q (n+j))) := by
  induction l generalizing n j with
  | nil => simp at e
  | cons a l ih =>
    simp only [lines,Bool.and_eq_true] at c
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at e
      subst a
      have d := c.1
      simp only [line] at d
      rw [Nat.add_zero]
      split at d
      · exact .inl (by assumption)
      exact .inr (of_decide_eq_true d)
    | succ j =>
      rw [List.getElem?_cons_succ] at e
      rw [show n+j.succ=n+1+j by omega]
      exact ih c.2 e

theorem tested {t : Bool → List Shape} (c : test t s p x v) : Rate t s p x v := by
  simp only [test,Bool.and_eq_true] at c
  have a := checked c.1.1.1
  refine ⟨a,?_,?_⟩
  · intro i h
    have l := cover (filled 350 (by decide : 600000 < bias 20)) a c.1.1.2 h
    rwa [filling h (by decide)] at l
  intro q j b _ f
  have e : lines s p q x v 0 (t q) := by cases q;exact c.1.2;exact c.2
  simpa only [Nat.zero_add] using read e f

end Rate

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
