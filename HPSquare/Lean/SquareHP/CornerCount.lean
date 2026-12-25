module

public import SquareHP.EdgeConstant

/-! A turning arc would give three corners of equal potential. A
    permutation with exactly two labels per page excludes this. -/
@[expose] public section
namespace SquareHP
open Quadrant

def Balanced (G : Signs → ℤ) :=
  ∀ x y : Bool, G (x,y) = G (x,!y) → G (x,y) ≠ G (!x,y)

theorem balanced_of_pairing {G : Signs → ℤ} (e : Signs ≃ Signs)
    (same : ∀ s t, G (e s) = G (e t) → s.2 = t.2) : Balanced G := by
  have proj (s t : Signs) (h : G s = G t) : (e.symm s).2 = (e.symm t).2 :=
    same _ _ (by simpa using h)
  intro x y u v
  have one := proj _ _ u
  have two := proj _ _ v
  have a : e.symm (x,y) ≠ e.symm (x,!y) := by simp
  have b : e.symm (x,y) ≠ e.symm (!x,y) := by simp
  have c : e.symm (x,!y) ≠ e.symm (!x,y) := by simp
  exact (show ∀ i j k : Signs, i.2 = j.2 → i.2 = k.2 → i ≠ j → i ≠ k → j ≠ k → False
    by
      rintro ⟨i,d⟩ ⟨j,p⟩ ⟨k,q⟩
      simp only [ne_eq,Prod.mk.injEq]
      rintro rfl rfl
      cases i <;> cases j <;> cases k <;> simp) _ _ _ one two a b c

namespace Fold.Crossing
variable {w : Word} {f : Fold w} {o : Site} {r : ℤ} {a b : ℕ} {F : Site → ℤ}
  (C : f.Crossing o r a b F)
include C

theorem straight {u v : Site} (pos : 0 < r) (hu : u ∈ dirs) (hv : v ∈ dirs)
    (enter : OpenSide (-u) o (f.atTime a) r) (leave : OpenSide v o (f.atTime b) r)
    (bal : Balanced (fun s => F (cornerFace o r s))) : u = v := by
  by_contra ne
  obtain ⟨x,y,p,q,l,h⟩ := free_corner hu hv ne
  have col := C.along_x pos (enter.off_x (dir_neg hu) p) (leave.off_x hv q)
  have row := C.along_y pos (enter.off_y (dir_neg hu) l) (leave.off_y hv h)
  exact bal x y ((col y).trans (col (!y)).symm) ((row x).trans (row (!x)).symm)

end Fold.Crossing
end SquareHP
