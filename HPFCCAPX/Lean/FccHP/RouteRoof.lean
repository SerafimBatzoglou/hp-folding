module

public import FccHP.RouteLines

/-! The high portion of a join lies in one private Z plane and
meets the ceiling Y = H only at the two endpoints. -/
@[expose] public section
namespace FccHP.Route
variable {v u H z d l : ℤ}
open Connect

def Roof (u v H z : ℤ) (x : Site) :=
  x.2.2 = z ∧ (H < x.2.1 ∨ x = (u,H,z) ∨ x = (v,H,z))

theorem even_roof (width : v < u) (rise : 0 < d) :
    Connect (u,H,z) (v,H,z) (2*d+(u-v)) (Roof u v H z) := by
  let top := H+d
  have up : H < top := by unfold top; omega
  have a := yline u H z top up.le
  have b := (xline v top z u width.le).flip
  have c := (yline v H z top up.le).flip
  have ab := a.join b (by rintro ⟨x,y,w⟩; simp; omega)
  have abc := ab.join c (by rintro ⟨x,y,w⟩; simp; omega)
  rw [show 2*d+(u-v) = top-H+(u-v)+(top-H) by omega]
  exact abc.mono (by rintro ⟨x,y,w⟩; simp [Roof]; omega)

theorem odd_roof (width : v < u) (rise : 0 < d) :
    Connect (u,H,z) (v,H,z) (2*d+(u-v)-1) (Roof u v H z) := by
  let top := H+d
  have up : H < top := by unfold top; omega
  have a := yline u H z (top-1) (by omega)
  have dia := Connect.step (corner u (top-1) z)
  rw [sub_add_cancel] at dia
  have b := (xline v top z (u-1) (by omega)).flip
  have c := (yline v H z top up.le).flip
  have ad := a.join dia (by rintro ⟨x,y,w⟩; simp; omega)
  have adb := ad.join b (by rintro ⟨x,y,w⟩; simp; omega)
  have all := adb.join c (by rintro ⟨x,y,w⟩; simp; omega)
  rw [show 2*d+(u-v)-1 = (top-1-H)+1+(u-1-v)+(top-H) by omega]
  exact all.mono (by rintro ⟨x,y,w⟩; simp [Roof]; omega)

theorem roof (width : v < u) (length : u-v+1 ≤ l) :
    Connect (u,H,z) (v,H,z) l (Roof u v H z) := by
  let d := (l-(u-v)+1)/2
  have pos : 0 < d := by unfold d; omega
  have eq : l = 2*d+(u-v) ∨ l = 2*d+(u-v)-1 := by unfold d; omega
  rcases eq with e|e
  · rw [e]; exact even_roof width pos
  · rw [e]; exact odd_roof width pos

end FccHP.Route
