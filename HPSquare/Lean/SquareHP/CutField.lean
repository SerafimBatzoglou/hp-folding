module

public import SquareHP.FacePath
public import SquareHP.AxisMeet

/-! Inside a reading square, a boundary-to-boundary subwalk has an
    exact dual potential. Only an endpoint on the right boundary creates
    a nonzero horizontal charge on internal edges. -/
@[expose] public section
namespace SquareHP
open Flux

def cap (o : Site) (r : ℤ) (p z : Site) : ℤ :=
  if p.1 = o.1+r ∧ p.2 ≤ z.2 then 1 else 0

theorem cap_jump {o p x y : Site} {r : ℤ} (e : supDist o p = r) (a : Adj x y)
    (l : FaceArea o r (left x y)) (h : FaceArea o r (left y x)) :
    jump (cap o r p) x y = charge x y p := by
  have t := unit_cases a
  unfold supDist at e
  unfold FaceArea at l h
  unfold jump charge
  unfold left at l h ⊢
  rcases t with u|u|u|u
  all_goals
    simp only [cap,ray,south,west] at l h ⊢
    split_ifs at * <;> omega

namespace Fold
variable {w : Word} (f : Fold w) (o : Site) (r : ℤ) (a b : ℕ)

def localField (z : Site) : ℤ :=
  f.paint b z - f.paint a z + cap o r (f.atTime b) z - cap o r (f.atTime a) z

structure Crossing (F : Site → ℤ) : Prop where
  lt : a < b
  len : b < w.length
  inner : ∀ t, a < t → t < b → supDist o (f.atTime t) < r
  read : ∀ x y, Adj x y → FaceArea o r (left x y) → FaceArea o r (left y x) →
    jump F x y = f.flow b x y - f.flow a x y

variable {o r a b}

theorem crossing (h : a < b) (g : b < w.length)
    (i : supDist o (f.atTime a) = r) (j : supDist o (f.atTime b) = r)
    (clear : ∀ t, a < t → t < b → supDist o (f.atTime t) < r) :
    f.Crossing o r a b (f.localField o r a b) := by
  refine ⟨h,g,clear,?_⟩
  intro x y adj u v
  have m := cap_jump i adj u v
  have n := cap_jump j adj u v
  have p := f.jump_paint g adj
  have q := f.jump_paint (h.trans g) adj
  unfold jump at m n p q ⊢
  unfold localField
  omega

end Fold
end SquareHP
