module

public import FccHP.NetLayer

/-! Compile every cell of every time step with one bounded sum for each index. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {K R J N : S → ℕ} (idx : Cell D ≃ Fin d)

theorem tick (p : Params C K R) (j : Num C 2 J) :
    Columns C 23 61 (fun s => tickNodes idx (C.u s) (K s) (R s) (J s)) := by
  let M := fun s => (R s+R s+1)*d
  let x := fun z : Index M => (address idx (R z.1)).symm z.2
  have v := index C M
  have a := axis idx (R := fun z : Index M => R z.1) (j := fun z => z.2) v
  have l := label idx (R := fun z : Index M => R z.1) (j := fun z => z.2) v
  have h := ((p.start d j).lift M).add (v.mul (const _ (Flat.cost d)))
  have w := byHead idx (x := x) (p.lift M) (j.lift M) h a l
  exact Columns.each (p.rows d) w (by decide)

theorem range (n : ℕ) (f : ℕ → List X) :
    (List.ofFn fun i : Fin n => f i.val).flatten = (List.range n).flatMap f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.flatten_append,List.range_succ,
      List.flatMap_append]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    simp

theorem run (p : Params C K R) (j : Num C 2 J) :
    Columns C 25 63 (fun s => (List.range (J s)).flatMap (tickNodes idx (C.u s) (K s) (R s))) := by
  have w := tick idx (p.lift J) ((index C J).widen (by decide : 0 ≤ 2))
  exact (Columns.each j w (by decide)).congr (fun s => range (J s) (tickNodes idx (C.u s) (K s) (R s)))
end FccHP.Net
