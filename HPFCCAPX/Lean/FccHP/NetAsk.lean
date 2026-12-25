module

public import FccHP.NetPresent

/-! For an in-range candidate index, append the binary symbol gate to the presence test. All other indices read blank. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {K R J N : S → ℕ} (idx : Cell D ≃ Fin d)
variable {f : S → Symbol → Bool}

theorem askInside (k : Num C 2 K) (n : Num C 16 N) (j : Num C 5 J) (p : Pred C f)
    (h : ∀ s, J s < K s+1) :
    Columns C 22 57 (fun s => block (K s+1) Fin.val (N s) (ask (K s) (J s) (f s))) := by
  have w := gate (op := fun s a b => f s (if a then some b else none))
    (presentTip k n J) (j.widen (by decide)) (fun a b => (p _).widen (by decide))
    (by decide) (by decide)
  refine ((presentCols k n j).append w (by decide)).congr ?_
  intro s
  simp [ask,h s,block,tip]

theorem candidate (k : Num C 2 K) (n : Num C 16 N) (j : Num C 5 J) (p : Pred C f) :
    Columns C 23 58 (fun s => block (K s+1) Fin.val (N s) (ask (K s) (J s) (f s))) := by
  let H := fun s => J s < K s+1
  apply Columns.branch (b := 57) (l := 22) (j.lt (k.add (const C 1)))
  · exact askInside (k.take H) (n.take H) (j.take H) (p.take H) (fun x => x.property)
  let B := fun s => ¬H s
  have a := lit (b := fun x : Subtype B => f x.val none) (k.take B) (n.take B)
    (((p none).take B).widen (by decide))
  refine (a.widen (by decide : _ ≤ 22) (by decide : _ ≤ 57)).congr ?_
  intro x
  rw [ask,dite_eq_right x.property]
end FccHP.Net
