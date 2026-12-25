module

public import FccHP.UnaryTrace

/-! Binary ceiling logarithm, bounded powers of two and modular powers. The residue trace avoids ever writing the full power. -/
@[expose] public section
namespace FccHP.Unary
open Port (endpoint Fast)
open Program NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N t : ℕ}

theorem log (p : Value src n) : Value src (fun s => Nat.clog 2 (n s)) := by
  refine (p.word.apply Halve.machine).congr ?_
  intro s
  simp [Halve.result,Halve.val,show (unaries (n s)).length = n s+1 from Format.length_nat _]

theorem pow (p : Value src n) (q : Value src m) (h : ∀ s, 2^(n s) ≤ m s) :
    Value src (fun s => 2^(n s)) := by
  refine iterate p q (fun _ k => 2^k) (constant _ 1)
    (fun s _ e => (Nat.pow_le_pow_right (by decide) e).trans (h s)) ?_
  intro X r g u k w v
  exact (v.mul (constant r 2)).congr (fun _ => (pow_succ _ _).symm)

theorem modPow (a : Value src i) (p : Value src n) (q : Value src m) (h : ∀ s, 0 < m s) :
    Value src (fun s => (i s)^(n s) % (m s)) := by
  refine iterate p q (fun s k => (i s)^k % (m s))
    ((constant src 1).mod q) (fun s _ _ => (Nat.mod_lt _ (h s)).le) ?_
  intro X r g u k w v
  refine ((v.mul (Column.reindex a g u)).mod (Column.reindex q g u)).congr ?_
  intro x
  rw [pow_succ,Nat.mod_mul_mod]

theorem width (p : Value src n) : Value src (fun s => Protect.width (n s)) :=
  (log p).add (constant src 2)

theorem radix (p : Value src n) : Value src (fun s => 2^Protect.width (n s)) := by
  refine pow (width p) (((constant src 8).mul p).add (constant src 4)) ?_
  intro s
  by_cases z : 0 < n s
  · exact (Protect.width_bounds z).2.trans (by omega)
  rw [show n s = 0 by omega]
  decide

theorem prime (p : Value src n) : Value src (fun s => Protect.prime (n s)) := by
  apply search (n := fun s => Protect.half (n s))
  refine ((radix p).div (constant src 2)).congr ?_
  intro s
  rw [← Protect.double,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem length (p : Value src n) : Value src (fun s => Protect.length (n s)) :=
  (radix p).mul (radix p)

end FccHP.Unary
