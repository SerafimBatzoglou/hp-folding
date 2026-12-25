module

public import FccHP.NetLoad

/-! Serialize the complete variable-size initialization, using the exact gate prefix for each position. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {K R J N : S → ℕ} (idx : Cell D ≃ Fin d)
variable {x : ∀ s, Pins D (R s)}

theorem seedCols (p : Params C K R) (n : Num C 16 N)
    (a : Num C 4 (fun s => (x s).1.val)) (z : Num C 5 (fun s => (idx (x s).2).val)) :
    Columns C 25 60 (fun s => block (K s+1) Fin.val (N s) (first (C.u s) (K s) (x s))) := by
  let f := fun s y => decide ((initState D,y) = (x s).2)
  have w : Pred C f := by
    intro y
    have e := Net.table (j := fun s => idx (x s).2)
      (fun i => (decide ((initState D,y) = idx.symm i)).toNat) z
    exact e.congr fun s => by simp [f]
  apply loading (i := fun s => offset (R s) (x s).1) p.k n w
  · refine (a.lt p.r).congr ?_
    intro s
    unfold offset
    exact if_congr (by omega) rfl rfl
  refine ((a.sub p.r).widen (by decide : _ ≤ 5)).congr ?_
  intro s
  unfold offset
  omega

theorem boot (p : Params C K R) :
    Columns C 27 62 (fun s => initNodes idx (C.u s) (K s) (R s)) := by
  let M := fun s => (R s+R s+1)*d
  let x := fun z : Index M => (address idx (R z.1)).symm z.2
  have v := index C M
  have a := axis idx (R := fun z : Index M => R z.1) (j := fun z => z.2) v
  have l := label idx (R := fun z : Index M => R z.1) (j := fun z => z.2) v
  have b := prefixSize idx (i := fun z : Index M => z.2) (p.lift M) (v.widen (by decide))
  have w := seedCols idx (x := x) (p.lift M) ((const _ 0).add b) a l
  exact Columns.each (p.rows d) w (by decide)
end FccHP.Net
