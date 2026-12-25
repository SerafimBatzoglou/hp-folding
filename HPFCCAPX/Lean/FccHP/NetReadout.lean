module

public import FccHP.NetObserve

/-! Serialize the complete readout, including time zero and the final output bit. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {K R J N : S → ℕ} (idx : Cell D ≃ Fin d)

def last (idx : Cell D ≃ Fin d) (u : Data) (k r j m : ℕ) :=
  uniform (k+1) (1+d*(1+1)) (numbers idx u k r j) (base d k r j) (reads idx r m)

theorem readout (p : Params C K R) (j : Num C 2 J) (q : Num C 2 N) :
    Columns C 21 59 (fun s => last idx (C.u s) (K s) (R s) (J s) (N s)) := by
  let M := fun s => N s+1
  have z := index C M
  have h := ((p.start d j).lift M).add (z.mul (const _ (1+d*(1+1))))
  have a := readAt (p.lift M) z
  have b := observe idx (x := fun z : Index M => loc (R z.1) z.2.val)
    (p.lift M) (j.lift M) h a
  exact Columns.each (q.add (const C 1)) b (by decide)
end FccHP.Net
