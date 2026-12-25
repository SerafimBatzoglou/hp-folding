module

public import FccHP.LayoutTail

/-! Split the exact serialized source instance into the three dimensions, circuit data and padded witness. -/
@[expose] public section
namespace FccHP.Layout
open Source Verifier Protect NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

variable {P : Source.Problem} (A : Algorithm P)

def middle (x : Format.Input) :=
  (Format.sense.write x.mode ++ (Format.circuit x.t x.n).write x.obj.circuit) ++
    (Format.rows (Format.wire x.t x.n) x.m).write x.obj.bits

theorem split (u : Data) :
    (A.input u).pack =
      pre (A.input u) ++ middle (A.input u) ++ padded A.length (u,A.solve u) := by
  rw [remainder,← suffix A]
  simp only [Format.body,Format.Field.prod,middle,List.append_assoc]
  rfl

theorem ends :
    Nonempty (TM0ComputableInPolyTime id id (fun u => pre (A.input u))) ∧
    Nonempty (TM0ComputableInPolyTime id id A.solve) ∧
    Nonempty (TM0ComputableInPolyTime Machine.pair id (padded A.length)) ∧
    ∀ u, (A.input u).pack =
      pre (A.input u) ++ middle (A.input u) ++ padded A.length (u,A.solve u) :=
  ⟨generated A,⟨A.runtime⟩,pad_machine _,split A⟩

end FccHP.Layout
