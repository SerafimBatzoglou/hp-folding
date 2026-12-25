module

public import FccHP.NetAsk

/-! Select the input prefix, padded candidate test, or blank on the appropriate domain. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {K R J N : S → ℕ} (idx : Cell D ≃ Fin d)
variable {f : S → Symbol → Bool}

def positiveLoad (u : Data) (k i : ℕ) (f : Symbol → Bool) : Form (Fin (k+1)) :=
  if i < (pairBits u []).length then .lit (f ((pairBits u [])[i]?))
  else ask k (i-(pairBits u []).length) f

theorem loadRight (k : Num C 2 K) (n : Num C 16 N) (j : Num C 5 J) (p : Pred C f) :
    Columns C 24 59 (fun s => block (K s+1) Fin.val (N s)
      (positiveLoad (C.u s) (K s) (J s) (f s))) := by
  let H := fun s => J s < (pairBits (C.u s) []).length
  have w : Num C 1 (fun s => (pairBits (C.u s) []).length) :=
    (((const C 2).mul (lengths C).1).add (const C 1)).congr
      (fun s => (Layout.start_eq (C.u s)).symm)
  apply Columns.branch (b := 58) (l := 23) (j.lt w)
  · have t := (p.take H).input (j.take H) (fun x => x.property)
    have g := lit (b := fun x : Subtype H =>
      f x.val ((pairBits (C.u x.val) [])[J x.val]?)) (k.take H) (n.take H) t
    refine (g.widen (by decide : _ ≤ 23) (by decide : _ ≤ 58)).congr ?_
    intro x
    rw [positiveLoad,ite_eq_left x.property]
  let B := fun s => ¬H s
  have g := candidate (k.take B) (n.take B) ((j.sub w).take B) (p.take B)
  refine g.congr ?_
  intro x
  rw [positiveLoad,ite_eq_right x.property]

theorem loading {i : S → ℤ} (k : Num C 2 K) (n : Num C 16 N) (p : Pred C f)
    (neg : Num C 4 (fun s => flag (i s < 0))) (j : Num C 5 (fun s => (i s).toNat)) :
    Columns C 25 60 (fun s => block (K s+1) Fin.val (N s) (loadAt (C.u s) (K s) (i s) (f s))) := by
  let H := fun s => i s < 0
  apply Columns.branch (b := 59) (l := 24) neg
  · have g := lit (b := fun x : Subtype H => f x.val none) (k.take H) (n.take H)
      (((p none).take H).widen (by decide))
    refine (g.widen (by decide : _ ≤ 24) (by decide : _ ≤ 59)).congr ?_
    intro x
    simp only [loadAt]
    rw [ite_eq_left x.property]
  let B := fun s => ¬H s
  refine (loadRight (k.take B) (n.take B) (j.take B) (p.take B)).congr ?_
  intro x
  simp only [loadAt]
  rw [ite_eq_right x.property]
  rfl
end FccHP.Net
