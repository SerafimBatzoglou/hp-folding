module

public import CubicHP.StackSymbolBits

/-! Supply the symbol program at every used level of the reduction from its already computed scale. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open Amplify CubicHP.Code Tower

theorem symbols (B : ℕ) : Coding.SymbolProgram B := by
  intro U k x i v q _ _ sc num src
  let e := fun u => Threshold.exponent (Q threshold) 36 (Coded.steps B (k u))
  let l := fun u => logScale (e u) (i u)
  let s := fun u => scale (Coding.radius B (k u)) (i u)
  have depth : Count k x l := by
    apply (Coding.logTwo sc).congr
    intro u
    change (scale (2^(e u)) (i u)).log2 = l u
    rw [← Tower.scale_eq,Nat.log2_eq_log_two,Nat.log_pow (by decide : 1 < 2)]
  have width : ∀ u, 2*s u*(20*s u+1) ≤ (s u)^4 :=
    fun u => symbol_bits ((Coding.large B (k u)).trans (scale_le _ _))
  exact levelFast (i := fun u => l u+1) (j := fun u => l u*8)
    (t := fun u => 2*s u) (n := fun u => bits (Coding.radius B (k u)) (i u+1))
    (m := fun u => 20*s u) (w := fun u => (s u)^4)
    (fun u => port_width (e u) (i u)) (fun u => input_width (e u) (i u))
    width v q depth.succ (depth.mul (.const _ _ 8))
    ((Count.const _ _ 2).mul sc) ((Count.const _ _ 20).mul sc) (sc.pow 4) src num

end CubicHP.Machine.Stack.BinaryTower
