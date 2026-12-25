module

public import FccHP.NetLocate

/-! Generate one output value by testing every label at that tape position. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {K R J N : S → ℕ} (idx : Cell D ≃ Fin d)

theorem inverse {i : S → Fin d} (q : Num C 0 (fun s => (i s).val)) :
    Num C 6 (fun s => (idx (idx.symm (i s))).val) :=
  (q.widen (by decide : 0 ≤ 6)).congr (fun _ => by simp)

theorem observe (p : Params C K R) (j : Num C 2 J) (n : Num C 6 N)
    {x : ∀ s, Axis (R s)} (a : Num C 8 (fun s => (x s).val)) :
    Columns C 19 57 (fun s =>
      block (K s+1) (numbers idx (C.u s) (K s) (R s) (J s)) (N s)
        (observeBit idx (x s) (fun t => t.getD false))) := by
  let M := fun _ : S => d
  let y := fun z : Index M => idx.symm z.2
  let v := fun z : Index M => (x z.1,y z)
  have h := index C M
  have g := pins idx (x := v) (p.lift M) (j.lift M) (a.lift M)
    (inverse idx (i := fun z : Index M => z.2) h)
  have b := gate (op := fun z a _ => a && (y z).2.getD false) g g (fun a _ =>
    (Net.table (j := fun z : Index M => z.2) (fun i => (a && (idx.symm i).2.getD false).toNat)
      h).widen (by decide)) (by decide) (by decide)
  unfold observeBit
  refine choices (k := fun _ => 1) (l := 17) (d := 53)
    (fun _ => idx) _ _ (fun _ _ => rfl) (fun _ => by decide)
    ((p.k.add (const C 1)).widen (by decide : _ ≤ 6)) n
    ((const C 1).widen (by decide)) ((const C d).widen (by decide))
    (by decide) (by decide) ?_ (by decide)
  exact b
end FccHP.Net
