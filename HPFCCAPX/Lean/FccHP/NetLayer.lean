module

public import FccHP.NetCell

/-! Compile both disjunctions in a transition formula. The starts of alternatives are computed directly. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {K R J N : S → ℕ} (idx : Cell D ≃ Fin d)
variable {x : ∀ s, Pins D (R s)}

theorem byNeighbor {h : S → Fin d} (p : Params C K R) (j : Num C 2 J) (n : Num C 6 N)
    (a : Num C 4 (fun s => (x s).1.val)) (z : Num C 5 (fun s => (idx (x s).2).val))
    (l : Num C 0 (fun s => (h s).val)) :
    Columns C 19 57 (fun s =>
      block (K s+1) (numbers idx (C.u s) (K s) (R s) (J s)) (N s)
        (Form.someOf idx (entry (x s) (idx.symm (h s))))) := by
  let M := fun _ : S => d
  refine choices (k := fun _ => 1) (l := 17) (d := 53)
    (fun _ => idx) _ _ (fun _ _ => rfl) (fun _ => by decide)
    ((p.k.add (const C 1)).widen (by decide : _ ≤ 6)) n
    ((const C 1).widen (by decide)) ((const C d).widen (by decide))
    (by decide) (by decide) ?_ (by decide)
  exact transition idx (x := fun z : Index M => x z.1) (h := fun z => h z.1) (y := fun z => z.2)
    (p.lift M) (j.lift M) (a.lift M) (z.lift M) (l.lift M) (index C M) _

theorem byHead (p : Params C K R) (j : Num C 2 J) (n : Num C 6 N)
    (a : Num C 4 (fun s => (x s).1.val)) (z : Num C 5 (fun s => (idx (x s).2).val)) :
    Columns C 21 59 (fun s =>
      block (K s+1) (numbers idx (C.u s) (K s) (R s) (J s)) (N s)
        (Source.table idx (x s))) := by
  let M := fun _ : S => d
  unfold Source.table
  refine choices (k := fun _ => 1+d*(1+1)) (l := 19) (d := 57)
    (fun _ => idx) _ _ (fun _ _ => existsCost _ _ (fun _ => rfl)) (fun _ => by omega)
    ((p.k.add (const C 1)).widen (by decide : _ ≤ 6)) n
    ((const C _).widen (by decide)) ((const C d).widen (by decide))
    (by decide) (by decide) ?_ (by decide)
  have e := (n.lift M).add ((index C M).mul (const _ (1+d*(1+1))))
  exact byNeighbor idx (x := fun z : Index M => x z.1) (h := fun z => z.2)
    (p.lift M) (j.lift M) e (a.lift M) (z.lift M) (index C M)
end FccHP.Net
