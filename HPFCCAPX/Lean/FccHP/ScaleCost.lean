module

public import FccHP.ScaleTrace

/-! Compute threshold bits and the range check using two bounded passes. Neither the input value nor its scaled value needs a unary representation. -/
@[expose] public section
namespace FccHP.Scale
open Port (endpoint Fast)
open Program NPComplete.CookLevin Valuation
open Column (reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v : S → ℕ → Bool}

theorem carryCost (p : Bits src m v) (q : Value src i) (e : ∀ s, i s ≤ m s) (a c : ℕ) :
    Value src (fun s => carry a c (v s) (i s)) := by
  refine trace q (a+c) (fun s => carry a c (v s))
    ((constant src c).congr fun _ => (first _ _ _).symm) (fun _ k => bound _ _ _ k) ?_
  intro X r g u j w t
  have d := p.atPos g u (fun x => (j x).val) (fun x => (j x).isLt.trans_le (e _)) w
  exact ((t.add ((constant r a).mul d)).div (constant r 2)).congr fun _ => (up _ _ _ _).symm

theorem upperCost (p : Bits src m v) (y : Value src m) (q : Value src i)
    (e : ∀ s, i s ≤ m s) (h : 0 < B) :
    Value src (fun s => upper B (v s) (m s) (i s)) := by
  refine trace q (B*2) (fun s => upper B (v s) (m s))
    ((constant src 0).congr fun _ => (begin _ _ _).symm)
    (fun _ _ => (Nat.mod_lt _ (by positivity)).le) ?_
  intro X r g u j w t
  have z (x : X) := (j x).isLt.trans_le (e _)
  have d := p.atPos g u (fun x => m (g x) - ((j x).val+1))
    (fun x => by have := z x; omega) ((reindex y g u).sub (w.add (constant r 1)))
  exact ((d.add ((constant r 2).mul t)).mod (constant r (B*2))).congr
    fun x => (down B _ (z x)).symm

theorem bitCost (p : Bits src m v) (y : Value src m) (q : Value src i)
    (e : ∀ s, i s ≤ m s) (a c : ℕ) (h : 0 < B) :
    Value src (fun s => (Valuation.bit (scaled a B c (v s) (m s)) (i s)).toNat) := by
  have w := upperCost p y (y.sub q) (fun _ => Nat.sub_le _ _) h
  have u := (carryCost p q e a c).add ((constant src a).mul w)
  exact ((u.mod (constant src (B*2))).div (constant src B)).congr
    fun s => (bit_eq a B c (v s) (e s)).symm

theorem fitsCost (p : Bits src m v) (y : Value src m) (a c : ℕ) (h : 0 < B) :
    Unary.Test src (fun s => scaled a B c (v s) (m s) < 2^m s) :=
  (Unary.Test.lt (carryCost p y (fun _ => le_rfl) a c) (constant src B)).iff
    (fun s => (fits a c (v s) (m s) h).symm)

end FccHP.Scale
