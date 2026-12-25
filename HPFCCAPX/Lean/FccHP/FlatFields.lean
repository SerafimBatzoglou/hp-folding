module

public import FccHP.FlatSchedule

/-! Serialize columns in the existing order. The operation column is a four-bit truth table per gate. -/
@[expose] public section
namespace FccHP.Flat
open Source Verifier Protect Layout NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

def leftPart (x : Node) := Format.unaries x.left
def rightPart (x : Node) := Format.unaries x.right
def bits (x : Node) := [x.op false false,x.op false true,x.op true false,x.op true true]

def data (l : List Node) :=
  l.flatMap leftPart ++ l.flatMap rightPart ++ l.flatMap bits

theorem rows (e : Format.Field X) (n : ℕ) (f : Fin n → X) :
    (Format.rows e n).write f = (List.ofFn (e.write ∘ f)).flatten := by
  induction n with
  | zero => simp [Format.rows,Format.empty]
  | succ n ih =>
    change e.write (f 0) ++ (Format.rows e n).write (fun i => f i.succ) = _
    rw [ih,List.ofFn_succ,List.flatten_cons]
    rfl

theorem circuit (C : Circuit t n) :
    (Format.circuit t n).write C =
      data (List.ofFn (entries C)) ++ Format.unaries (rank C.out) := by
  simp only [Format.circuit,Format.raw,Format.Field.via,Format.Field.prod,rows,
    data,List.flatMap_def,List.map_ofFn,List.append_assoc]
  rfl

theorem middle (x : Format.Input) :
    Layout.middle x = Format.sense.write x.mode ++
      data (List.ofFn (entries x.obj.circuit)) ++
      Format.unaries (rank x.obj.circuit.out) ++
      (List.ofFn fun i => Format.unaries (rank (x.obj.bits i))).flatten := by
  rw [Layout.middle,circuit,rows]
  simp only [List.append_assoc]
  rfl

end FccHP.Flat
