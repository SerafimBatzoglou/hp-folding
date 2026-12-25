module

public import FccHP.RotationNext

/-! Stop growing once the requested order is reached. Both branches are total on all bit strings. -/
@[expose] public section
namespace FccHP.Rotation
open Port (endpoint Fast)
open Expander (Seed Powers)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N D m n t i j q : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

theorem writer (C : Context S) (hq : 0 < q) (H : Seed q) :
    Series.Word C 31 58 (fun s => build H (C.a s)) := by
  have m := (root (const C 1)).mul (const C (q^8))
  let L := fun s => get (C.a s) 1 * q^8 * q^4
  have w := cost hq H (index C L)
  have z := (Series.unary w.1 (by decide)).append
    ((Series.unary w.2 (by decide)).append (empty _) (by decide)) (by decide)
  have r := Series.Word.each (m.mul (const C (q^4))) z (by decide)
  have b := (Series.unary m (by decide)).append r (by decide)
  exact (Series.unary (root (const C 0)) (by decide)).append b (by decide)

def step (H : Seed q) (a : Data) := if get a 1 < get a 0 then build H a else a

theorem stepCost (hq : 0 < q) (H : Seed q) : Fast (step H) := by
  have a := writer home hq H
  have b := Keep.raw home true
  have p := (root (const home 1)).lt (root (const home 0))
  have h : Series.Word home 32 59 (fun s => step H (home.a s)) := by
    constructor
    · exact p.choose a.size (b.size.widen (by decide)) |>.congr fun s => by
        simp only [step,Keep.select,↓reduceIte]; split <;> rfl
    intro i v
    exact p.choose (a.atPos i v) ((b.atPos i v).widen (by decide)) |>.congr fun s => by
      simp only [step,Keep.select,↓reduceIte]; split <;> rfl
  obtain ⟨w⟩ := Series.compile (F := fun x => step H x.2) h (by decide) (by decide)
  exact ⟨w.unary⟩

end FccHP.Rotation
