module

public import FccHP.ScaleQuotient

/-! Run a unary recurrence that only needs to read valid positions of a bit array. -/
@[expose] public section
namespace FccHP.Scale
open Port (endpoint Fast)
open Program NPComplete.CookLevin Valuation
open Column (reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v : S → ℕ → Bool}

theorem trace (p : Value src n) (b : ℕ) (f : S → ℕ → ℕ)
    (z : Value src (fun s => f s 0)) (size : ∀ s k, f s k ≤ b)
    (step : ∀ {X : Type} {r : X → Data} (g : X → S), Output r (fun x => src (g x)) →
      ∀ l : ∀ x, Fin (n (g x)), Value r (fun x => (l x).val) →
      Value r (fun x => f (g x) (l x).val) →
      Value r (fun x => f (g x) ((l x).val+1))) :
    Value src (fun s => f s (n s)) := by
  refine Stages.run p (constant src (b+1)) (fun s k => unaries (f s k)) z ?_ ?_
  · intro s k _
    exact (Format.length_nat _).le.trans (Nat.succ_le_succ (size s k))
  intro X r g u l h w
  exact step g u l h w

def Bits (src : S → Data) (m : S → ℕ) (v : S → ℕ → Bool) :=
  Column.Read src m (fun s j => (v s j.val).toNat)

theorem Bits.atPos (p : Bits src m v) {r : X → Data} (g : X → S)
    (u : Output r (fun x => src (g x))) (k : X → ℕ)
    (l : ∀ x, k x < m (g x)) (a : Value r k) :
    Value r (fun x => (v (g x) (k x)).toNat) := by
  unfold Bits at p
  exact p.atRow g u (fun x => ⟨k x,l x⟩) a

end FccHP.Scale
