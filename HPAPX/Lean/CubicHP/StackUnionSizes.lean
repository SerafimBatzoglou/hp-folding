module

public import CubicHP.StackSigmaIndex

/-! Implement the exact integer copy counts, including the additional copy at divisibility. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Unions

open Ratios Threshold
variable {U : Type} {k : U → Factor} {x : U → Tape} {J r : Factor → ℕ}

structure Sizes (k : U → Factor) (x : U → Tape) (J r : Factor → ℕ)
    (s : ∀ u, Fin (J (k u)) → ℕ) : Prop where
  radius : Count k x (fun u => r (k u))
  positive : ∀ a, 0 < r a
  rows : Counts k x s
  pos : ∀ u i, 0 < s u i

variable {s : ∀ u, Fin (J (k u)) → ℕ}
  {i : ∀ u, Fin (J (k u))}

theorem Sizes.take {W : Type} (a : Sizes k x J r s) {z : W → Tape} (f : W → U)
    (h : Fast (fun w => k (f w)) z (fun w => x (f w))) :
    Sizes (fun w => k (f w)) z J r (fun w => s (f w)) :=
  ⟨h.trans (a.radius.pull f),a.positive,a.rows.take f h,fun w => a.pos (f w)⟩

theorem Sizes.base (a : Sizes k x J r s) :
    Count k x (fun u => Threshold.base (r (k u)) (s u)) :=
  (((Count.const k x 2).mul a.radius).pow2
    (Count.of_key k x (fun t => 2^(2*r t)))).add a.rows.sum

theorem Sizes.target (a : Sizes k x J r s)
    (h : Count k x (fun u => (i u).val)) :
    Count k x (fun u => Threshold.target (r (k u)^100) (Threshold.base (r (k u)) (s u)) (i u)) := by
  apply a.base.mul
  apply Scale.powers_at (fun t => r t^100) J (fun t => Nat.pow_pos (a.positive t))
    (a.radius.pow 100) (a.rows.len.pred.sub h)
  intro u
  exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)

theorem Sizes.copies (a : Sizes k x J r s)
    (h : Count k x (fun u => (i u).val)) :
    Count k x (fun u => count (r (k u)) (s u) (i u)) :=
  ((a.target (i := i) h).div (a.rows.get i h) (fun u => a.pos u (i u))).succ

theorem Sizes.weights (a : Sizes k x J r s) :
    Counts k x (fun u => weight (r (k u)) (s u)) := by
  apply Table.ofFn a.rows.len
  intro W f z j src idx
  have b := a.take f src
  exact (b.copies (i := j) idx).mul (b.rows.get j idx)

theorem Sizes.total (a : Sizes k x J r s) :
    Count k x (fun u => Threshold.total (r (k u)) (s u)) := a.weights.sum

end CubicHP.Machine.Stack.Unions
