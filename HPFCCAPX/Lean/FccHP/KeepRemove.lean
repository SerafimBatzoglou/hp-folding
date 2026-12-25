module

public import FccHP.KeepSkip

/-! Erase the unary field without assuming a canonical end position for the simulated machine. -/
@[expose] public section
namespace FccHP.Keep
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

open Series Scan

variable {S : Type} (C : Context S)

theorem counter : Num C 5 (fun s => cut (C.a s)) := by
  let M := fun s => (C.a s).length
  let N := fun z : Index M => z.2.val+1
  have b := (index C M).add (const _ 1)
  have v := b.sum ((index (C.child M) N).read true)
  exact (((lengths C).2.sum (v.eq b)).add (const C 1))

def strip (a : Data) := a.drop (cut a)

theorem strip_ok (a : Data) (n : ℕ) : strip (Format.unaries n ++ a) = a := by
  have e : (Format.unaries n).length = n+1 := Format.length_nat n
  rw [strip,cut_eq,← e,List.drop_left]

theorem strip_word : Series.Word C 6 50 (fun s => strip (C.a s)) := by
  constructor
  · exact ((lengths C).2.sub (counter C)).congr (fun _ => List.length_drop.symm)
  intro i v
  refine ((v.add (counter C)).read true).congr ?_
  intro s
  simp [strip,cell,List.getElem?_drop,Nat.add_comm]

def remove (x : Data × Data) := pairBits x.1 (strip x.2)

theorem remove_word : Series.Word C 7 57 (fun s => remove (C.u s,C.a s)) :=
  framed C false (strip_word C)

theorem decoder : Nonempty (TM0ComputableInPolyTime FccHP.Machine.pair id remove) :=
  Series.machine (remove_word home) (by decide) (by decide)
end FccHP.Keep
