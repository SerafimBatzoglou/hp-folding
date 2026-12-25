module

public import FccHP.SeriesFields

/-! Uniform polynomial-time serialization of every output reference in one pass of the source word generator. -/
@[expose] public section
namespace FccHP.Series
open Scan NPComplete.CookLevin
open Format (Data)
variable {S T : Type} {b c d k l m n : ℕ}

variable {C : Context S} {t n m : S → ℕ}

theorem pin_fields (d : ℕ) (pt : Num C 2 t) (pn : Num C 2 n) (pm : Num C 2 m) :
    Word C 6 54 (fun s => Flat.pins d (t s) (n s) (m s)) := by
  let f := fun s => m s+1
  have z : Num C 2 f := pm.add (const C 1)
  have y := ((pm.lift f).sub (index C f)).mul (const (C.child f) (1+d*(1+1)))
  have x := ((pt.add pn).lift f).sub (y.add (const _ 1))
  have g : Num (C.child f) 4 (fun a => Layout.pin d (t a.1) (n a.1) (m a.1) a.2.val) :=
    x.widen (by decide)
  exact Word.each z (unary g (by decide)) (by decide)

variable {P : Source.Problem} (A : Source.Algorithm P)

theorem output_fields (C : Context S) :
    Word C 6 54 (fun s => Flat.pins A.alphabet (A.input (C.u s)).t
      (A.input (C.u s)).n (A.input (C.u s)).m) := by
  refine (pin_fields A.alphabet (polynomial C (A.length+1)) (polynomial C (Layout.gatePoly A))
    (polynomial C (A.L+A.T))).congr ?_
  intro s
  obtain ⟨e,h,g⟩ := Layout.dimensions A (C.u s)
  rw [e,h,g]


end FccHP.Series
