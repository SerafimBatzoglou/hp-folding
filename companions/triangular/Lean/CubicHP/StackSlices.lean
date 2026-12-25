module

public import CubicHP.StackWindowLayers
public import CubicHP.LayoutSlices

/-! Uniform generation of every shrinking layer, distinguishing the first transition from later ones. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Sim Wires.Layout
variable {U V R : Type} {k : U → R} {x : U → Tape}

variable {M : Computer} (E : Enumeration M) {n i stop t : U → ℕ}

theorem slice_rows (p : Rates) (width : Count k x n) (idx : Count k x i)
    (last : Count k x stop) :
    Rows k x (fun u => slice E (n u) (i u) (stop u) p) := by
  have b := last.sub (steps E width idx.succ)
  exact next_layer E p (width.add idx) b (b.sub (layer E p (width.add idx).succ)) (fun _ _ => 0)

theorem equal {j : U → ℕ} (a : Count k x i) (b : Count k x j) :
    Fast k x (fun u => [decide (i u = j u)]) := by
  apply ((a.le b).andBits (b.le a)).congr
  intro u
  apply congrArg (fun z => [z])
  exact Bool.eq_iff_iff.mpr (by simp; omega)

theorem update_rows (p : Rates) (width : Count k x n) (time : Count k x t)
    (last : Count k x stop) :
    Rows k x (fun u => slices E (n u) (t u) (stop u) p) := by
  apply Rows.back time
  intro W f z i src j
  have yes := slice_rows E p (count_from width src) j (count_from last src)
  have no := slice_rows E (later E) (count_from width src) j (count_from last src)
  apply ((equal j.succ (count_from time src)).guard yes no).congr
  intro v
  dsimp only
  by_cases e : (i v).val + 1 = t (f v) <;> simp [e]

end CubicHP.Machine.Stack.Pins
