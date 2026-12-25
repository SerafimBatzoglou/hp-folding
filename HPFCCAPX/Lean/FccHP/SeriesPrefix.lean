module

public import FccHP.SeriesPins

/-! The three dimension fields and direction bit are emitted on the same tape as the other data. -/
@[expose] public section
namespace FccHP.Series
open Scan NPComplete.CookLevin
open Format (Data)
variable {S T : Type} {b c d k l m n : ℕ}

variable {P : Source.Problem} (A : Source.Algorithm P) (C : Context S)

theorem header :
    Word C 3 53 (fun s => Layout.pre (A.input (C.u s))) := by
  have t := unary (polynomial C (A.length+1)) (by decide)
  have n := unary (polynomial C (Layout.gatePoly A)) (by decide)
  have m := unary (polynomial C (A.L+A.T)) (by decide)
  refine ((t.append n (by decide)).append m (by decide)).congr ?_
  intro s
  obtain ⟨e,h,g⟩ := Layout.dimensions A (C.u s)
  rw [Layout.pre,Layout.header,e,h,g,List.append_assoc]

theorem mode :
    Word C 0 50 (fun s => Format.sense.write (A.input (C.u s)).mode) :=
  literal C (match P.mode with | .maximize => true | .minimize => false)

theorem pad_cell (a : Data) (k i : ℕ) :
    cell (List.ofFn (Source.pad k a)) i =
      flag (i < k+1) * flag (cell a i = 1 ∨ flag (i = a.length) = 1) := by
  by_cases h : i < k+1
  · have e := Layout.marker [] a k i h
    simp only [Stream.bit,Layout.addMarker,Term.eval,↓reduceIte] at e
    rw [Op.apply,Op.apply] at e
    rw [← e,show flag (i < k+1) = 1 from ite_eq_left h,one_mul]
  rw [past _ _ (by simpa using le_of_not_gt h)]
  simp [flag,h]

theorem suffix (p : Polynomial ℕ) :
    Word C 2 52 (fun s => Layout.padded p (C.u s,C.a s)) := by
  have l := (polynomial C p).add (const C 1)
  constructor
  · exact l.congr (fun _ => List.length_ofFn.symm)
  intro i v
  have e := (v.read true).op (v.eq (lengths C).2) .either
  refine (((v.lt l).mul e).widen (by decide : _ ≤ 52)).congr ?_
  intro s
  exact (pad_cell (C.a s) (p.eval (C.u s).length) (i s)).symm

end FccHP.Series
