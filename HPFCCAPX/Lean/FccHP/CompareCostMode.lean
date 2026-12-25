module

public import FccHP.ScaleThreshold

/-! The mode is part of the tape. Select between the two fixed rounding rules using its bit. -/
@[expose] public section
namespace FccHP.CompareCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Valuation Verifier Layout
open Format (Input)
open Column (reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {t : S → ℕ} {T : ℕ} {R : ℚ}

def cutoff (p : Input) (R : ℚ) (l : ℕ) :=
  threshold p.mode R (p.obj.value p.baseline) l

theorem dispatch {d : S → Threshold.Mode} (a : Value src (fun s => (GateTape.modeBit (d s)).toNat))
    (f : Threshold.Mode → S → ℕ) (h : ∀ j, Value src (f j)) : Value src (fun s => f (d s) s) :=
  ((a.eq (constant src 1)).choose (h .maximize) (h .minimize)).congr fun s => by
    cases d s <;> rfl

theorem gateBit {p : S → Input} (u : GateTape.Objective src p)
    (j : ∀ s, Fin (p s).m) (v : Value src (fun s => (j s).val))
    (x y : Bool) (h : 1 < R) (l : ℕ) :
    Value src (fun s => (test (p s).mode (bit (cutoff (p s) R l) (j s).val) x y).toNat) := by
  refine dispatch u.mode (fun d s => (test d
    (bit (threshold d R ((p s).obj.value (p s).baseline) l) (j s).val) x y).toNat) ?_
  intro d
  have z := Scale.latch (v := fun s => Evaluate.digits (p s)) (Evaluate.bits u) u.width
    v (fun s => (j s).isLt.le) d h l
  exact RuleCost.mapped _ z (fun b => test d b x y)

theorem lastBit {p : S → Input} (u : GateTape.Objective src p)
    (x y : Bool) (h : 1 < R) (l : ℕ) :
    Value src (fun s => (finish (p s).m (p s).mode (cutoff (p s) R l) x y).toNat) := by
  refine dispatch u.mode (fun d s => (finish (p s).m d
    (threshold d R ((p s).obj.value (p s).baseline) l) x y).toNat) ?_
  intro d
  have z := Scale.inRange (v := fun s => Evaluate.digits (p s)) (Evaluate.bits u) u.width d h l
  refine (Value.choose z (constant src (y && x).toNat)
    (constant src (y && !GateTape.modeBit d).toNat)).congr ?_
  intro s
  change (if threshold d R ((p s).obj.value (p s).baseline) l < 2^(p s).m then _ else _) = _
  unfold Valuation.finish
  split <;> cases d <;> rfl

end FccHP.CompareCost
