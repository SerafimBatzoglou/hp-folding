module

public import FccHP.GraphRowParse

/-! Read dimensions from the old graph and write the exact next header and designated reading arrays on binary tapes. -/
@[expose] public section
namespace FccHP.GraphRow
open Iterate GraphTape Series Scan NPComplete.CookLevin
open Format (Data Field unary rows finite)
variable {N v m n t : ℕ} {S : Type} {C : Context S} {k b : ℕ}

theorem field_eq (a tail : Data) (k r : ℕ) (h : a.drop r = unary.write k ++ tail) :
    field a r = k ∧ a.drop (next a r) = tail := by
  have g : unary.write k = Format.unaries k := rfl
  have z : fieldSize a r = k+1 := by rw [fieldSize,h,g,Keep.cut_eq]
  rw [field,next,z,← List.drop_drop,h,← Format.length_nat,List.drop_left]
  rw [Format.length_nat]
  exact ⟨rfl,rfl⟩

theorem exact_dims (B : System N) :
    checks (encode B) = B.tests ∧ inputs (encode B) = N := by
  let b := (body N B.vars B.tests).write (fields B)
  let tail := unary.write B.tests ++ b
  have a := field_eq (encode B) (unary.write B.vars ++ tail) N 0 List.drop_zero
  have c := field_eq _ tail B.vars _ a.2
  have m := field_eq _ b B.tests _ c.2
  exact ⟨m.1,a.1⟩

def pre (t : ℕ) (a : Data) := head (checks a) (inputs a) t
def post (t : ℕ) (a : Data) := tail (checks a) (inputs a) t

theorem writers (t : ℕ) :
    Nonempty (TM0ComputableInPolyTime id id (pre t)) ∧
    Nonempty (TM0ComputableInPolyTime id id (post t)) := by
  obtain ⟨p,q⟩ := dimensions home
  obtain ⟨a⟩ := Series.compile (F := fun x => pre t x.2) (front p q t) (by decide) (by decide)
  obtain ⟨b⟩ := Series.compile (F := fun x => post t x.2) (back p q t) (by decide) (by decide)
  exact ⟨⟨a.unary⟩,⟨b.unary⟩⟩

theorem exact (B : System N) (t : ℕ) :
    encode (B.step t) = pre t (encode B) ++ center (B.step t) ++ post t (encode B) := by
  rw [pre,post,(exact_dims B).1,(exact_dims B).2]
  exact split B t
end FccHP.GraphRow
