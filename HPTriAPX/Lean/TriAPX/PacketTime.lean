module
public import TriAPX.FormulaTape

/-! The row number divided by seven selects an old clause. The
remainder chooses one of a fixed family of short output records. -/
@[expose] public section
namespace TriAPX.Source.Packet
open CubicHP.Machine CubicHP.Machine.Stack

def number : CubicHP.Amplify.Numbering Row :=
  ⟨7,(Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv⟩

variable {U R : Type} {k : U → R} {x : U → Tape} {v n : U → ℕ}
  {F : ∀ u, CubicHP.Clause.Formula (n u) (v u)} {j : ∀ u, Fin (n u)}

theorem record (len : Count k x n) (vars : Count k x v)
    (idx : Count k x (fun u => (j u).val))
    (addr : ∀ d, Count k x (fun u => ((F u).var (j u,d)).val))
    (sign : Selects k x (fun u d => (F u).sign (j u,d))) (a : Row) :
    Fast k x (fun u => Program.row (clause (F u) (j u) a)) := by
  have off (d : Fin 3) := (Count.const k x d.val).add ((Count.const k x 3).mul idx)
  have copyAt (d : Fin 3) (b : Bool) :
      Fast k x (fun u => Program.literal ⟨proxy (v u) (j u) d,b⟩) :=
    Fast.pair (vars.add (off d)) (Fast.const _ _ [b])
  rcases a with a|⟨d,b⟩
  · exact (copyAt 0 true).pair ((copyAt 1 true).pair (copyAt 2 true))
  have head := Fast.pair (addr d) (sign.truth fun s => bit (s d))
  have tail := Fast.pair (vars.add ((len.mul (.const _ _ 3)).add (off d)))
    (Fast.const _ _ [bit b])
  exact head.pair ((copyAt d false).pair tail)

theorem write (h : Forms.Ready k x F) : Program.Ready k x (fun u => formula (F u)) := by
  have a := h.len.mul (.const _ _ 3)
  apply Program.Ready.make (h.vars.add (a.add a)) (h.len.mul (.const _ _ 7))
  intro W f z i src idx
  obtain ⟨p,q⟩ := Count.split_fixed (n := fun w => n (f w)) number (i := i) idx
  let j := fun w => ((row (n (f w))).symm (i w)).1
  obtain ⟨b,c⟩ := h.get W f z j src p
  exact q (fun w u => Program.row (clause (F (f w)) (j w) u))
    (record (F := fun w => F (f w)) (j := j) (Pins.count_from h.len src)
      (Pins.count_from h.vars src) p b c)

end TriAPX.Source.Packet
