module

public import CubicHP.StackFold

/-! Truncated subtraction, comparison and multiplication at polynomial cost in unary size. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial
variable {U R : Type} {k : U → R} {x : U → Tape} {n m : U → ℕ}

theorem Bounds.mul (a : Bounds k x n) (b : Bounds k x m) :
    Bounds k x (fun u => n u * m u) := by
  intro r
  obtain ⟨P,c⟩ := a r
  obtain ⟨Q,d⟩ := b r
  refine ⟨P*Q,fun u e => ?_⟩
  rw [eval_mul]
  exact Nat.mul_le_mul (c u e) (d u e)

theorem Bounds.range {v : U → ℕ → ℕ} (h : Bounds k x n)
    (le : ∀ u i, i ≤ m u → v u i ≤ n u) :
    RangeBound k x m (fun u i => unary (v u i)) := by
  intro r
  obtain ⟨P,c⟩ := h r
  refine ⟨P,fun u e i hi => ?_⟩
  rw [unary_length]
  exact (le _ _ hi).trans (c u e)

namespace Count

theorem sub (a : Count k x n) (b : Count k x m) :
    Count k x (fun u => n u - m u) := by
  let f := fun u i => unary (n u - i)
  apply Fast.fold (a := f) b a (a.bound.range (fun _ _ _ => Nat.sub_le _ _))
  have h : Count _ _ (fun v : Visit m => n v.1-v.2.val) := Advance.state k x m f
  exact h.pred.congr fun _ => by omega

theorem le (a : Count k x n) (b : Count k x m) :
    Fast k x (fun u => [decide (n u ≤ m u)]) := by
  apply ((a.sub b).pos.map (!·)).congr
  intro u
  by_cases l : n u ≤ m u <;> simp [l,show (m u < n u) = (¬n u ≤ m u) from propext (by omega)]

theorem mul (a : Count k x n) (b : Count k x m) :
    Count k x (fun u => n u * m u) := by
  let f := fun u i => unary (n u * i)
  apply Fast.fold (a := f) b
  · exact Fast.const k x []
  · exact (a.bound.mul b.bound).range fun _ _ h => Nat.mul_le_mul_left _ h
  · have h : Count _ _ (fun v : Visit m => n v.1*v.2.val) := Advance.state k x m f
    have g : Count _ _ (fun v : Visit m => n v.1) :=
      (Advance.source k x m f).trans (a.pull Sigma.fst)
    exact (h.add g).congr fun v => (Nat.mul_succ _ _).symm

end Count

end CubicHP.Machine.Stack
