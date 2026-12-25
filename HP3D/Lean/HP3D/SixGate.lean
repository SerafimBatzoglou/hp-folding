module

public import HP3D.SixFace

/-! A concrete sufficient margin for the neighboring-window hypothesis. Do not assume a constant width for individual row lists. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns
noncomputable section
namespace FaceRows

variable {ι : Type} {t : Sample} {F : FaceRows ι t} {i : ι} {s : ℕ}
  {x : Fin s → ℤ} {w y z : ℤ}

def Clear (F : FaceRows ι t) (i : ι) (x : Fin s → ℤ) :=
  ∀ u, F.level i-8 ≤ u → u ≤ F.level i+6 → u ≠ F.level i →
    ∃ j, F.level j=u ∧ ∀ b, (F.panel j).margin s (x b)

theorem Clear.ray (h : F.Clear i x) (b : Fin s) (f : Bool) :
    Nonempty (F.Ray s (if f then 5 else 7) (x b) (F.level i) f) := by
  let m := if f then 5 else 7
  have rows (j : ℕ) (e : j ≤ m) : ∃ k, F.level k = next (F.level i) f j ∧
      (F.panel k).margin s (x b) := by
    obtain ⟨k,d,g⟩ := h (next (F.level i) f j)
      (by cases f <;> simp [m,next] at * <;> omega)
      (by cases f <;> simp [m,next] at * <;> omega)
      (by cases f <;> simp [next] <;> omega)
    exact ⟨k,d,g b⟩
  choose row spec using rows
  refine ⟨fun j => if a : j ≤ m then row j a else i,?_,?_⟩
  · intro j e
    rw [dite_eq_left (show j ≤ m from e)]
    exact (spec j e).1
  intro j e
  rw [dite_eq_left (show j ≤ m from e)]
  exact (spec j e).2

theorem Clear.enough (h : F.Clear i x) : Nonempty (F.Neighbors i x) :=
  ⟨fun b => (h.ray b false).some,fun b => (h.ray b true).some⟩

def band (s : ℕ) (w y z level u : ℤ) : Bool :=
  decide (y+8 ≤ level ∧ level+6 ≤ z ∧ (s:ℤ) ≤ u+1 ∧ u+s+1 ≤ w)

structure Rectangle (F : FaceRows ι t) (w y z : ℤ) : Prop where
  full : ∀ a, y ≤ a → a ≤ z → ∃ j, F.level j=a
  width : ∀ j, w ≤ (F.panel j).line.len
  start : ∀ j, (F.panel j).x=0

theorem Rectangle.tests (h : F.Rectangle w y z) (s : ℕ) (i : ι) :
    F.supported s i (F.panel i).x (F.panel i).line (band s w y z (F.level i)) := by
  intro u _ e
  have d := of_decide_eq_true e
  apply Clear.enough
  intro r l t _
  obtain ⟨j,g⟩ := h.full r (by omega) (by omega)
  refine ⟨j,g,fun b => ?_⟩
  rw [Panel.margin,h.start]
  dsimp only
  have := h.width j
  omega

end FaceRows
end

end Tiles

end HP3D.Profile.Runs
