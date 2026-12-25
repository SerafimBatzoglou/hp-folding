module

public import FccHP.ScaleRound

/-! Bit selection and overflow for the exact rational threshold at a fixed query. -/
@[expose] public section
namespace FccHP.Scale
open Port (endpoint Fast)
open Program NPComplete.CookLevin Valuation
open Column (reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v : S → ℕ → Bool}

theorem latch (p : Bits src m v) (y : Value src m) (q : Value src i)
    (e : ∀ s, i s ≤ m s) (d : Threshold.Mode) {R : ℚ} (h : 1 < R) (l : ℕ) :
    Value src (fun s => (Valuation.bit (threshold d R (low (v s) (m s)) l) (i s)).toNat) := by
  obtain ⟨a,b,c,hb,z⟩ := constants d h l
  exact (bitCost p y q e a c hb).congr fun s => by rw [z]; rfl

theorem inRange (p : Bits src m v) (y : Value src m)
    (d : Threshold.Mode) {R : ℚ} (h : 1 < R) (l : ℕ) :
    Unary.Test src (fun s => threshold d R (low (v s) (m s)) l < 2^m s) := by
  obtain ⟨a,b,c,hb,z⟩ := constants d h l
  exact (fitsCost p y a c hb).iff fun s => by rw [z]; rfl

end FccHP.Scale
