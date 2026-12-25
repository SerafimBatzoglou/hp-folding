module

public import SquareHP.Density

/-! Recover a dense box for the face region of an actual three-row cell.
    The length and load interfaces use measured word spacings. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program.Cell
open Flux
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word} (C : B.Cell f)

def rim := f.boundary C.p C.q C.l C.h
def samples (m : ℕ) := f.openArc (C.p m) (C.q m)
def length (r : ℕ) := spacing (C.p r) (C.q r)
def perimeter := C.length C.l + C.length C.h + 2*(C.h-C.l)

theorem support : Supported C.value C.rim :=
  f.field_support (by have := C.tall; omega) C.pair.first C.pair.second

theorem walk : Travel (f.pos (C.p C.l).val) (f.pos (C.p C.l).val) C.perimeter C.rim := by
  have a : C.l ≤ C.h := by have := C.tall; omega
  have z := (((f.travel_arc (C.p C.l) (C.q C.l)).join (f.travel_rail a C.pair.second)).join
    (f.travel_arc (C.q C.h) (C.p C.h))).join (f.travel_rail a C.pair.first).reverse
  rw [spacing_comm (C.q C.h)] at z
  unfold perimeter length
  rw [show spacing (C.p C.l) (C.q C.l) + spacing (C.p C.h) (C.q C.h) + 2*(C.h-C.l) =
      spacing (C.p C.l) (C.q C.l)+(C.h-C.l)+spacing (C.p C.h) (C.q C.h)+(C.h-C.l) by omega]
  exact z

structure Room (D : Box) (m : ℕ) (z e : ℤ) : Prop where
  bot : C.l < m
  top : m < C.h
  high : (C.perimeter : ℤ) ≤ 4*z+2*e
  border : D.border ≤ C.perimeter
  incl : ∀ x ∈ C.rim, D.Has x
  dense : D.Dense (C.samples m) z e

theorem room {m : ℕ} (a : C.l < m) (b : m < C.h) {z e : ℤ}
    (pos : 2 ≤ z) (nonneg : 0 ≤ e) (high : (C.perimeter : ℤ) ≤ 4*z+2*e)
    (load : z^2 ≤ (C.length m : ℤ)) :
    ∃ D, C.Room D m z e := by
  obtain ⟨D,w,p⟩ := C.walk.closed
  have card : (C.samples m).card = C.length m-1 := f.open_size _ _
  refine ⟨D,a,b,high,p,w,pos,nonneg,p.trans high,by omega,?_⟩
  intro x u
  obtain ⟨c,n⟩ := C.pair.inside B.tailed C.separate a b u
  exact D.mem_core.mpr (inner_box C.vanishes C.support w c n)

namespace Room
variable {C} {D : Box} {m : ℕ} {z e : ℤ} (R : C.Room D m z e)
include R

theorem contains : C.region ⊆ ↑D.faces := by
  intro x hx
  have r := face_box C.vanishes C.support R.incl (show C.value x ≠ 0 from hx)
  simp only [Finset.mem_coe,Box.faces,Finset.mem_product,Finset.mem_Ico]
  omega

theorem vacant :
    4*(((D.faces.filter fun x => C.value x = 0).card : ℤ)) ≤ e*(4*z+e)+4 :=
  R.dense.missing (fun _ a => (C.pair.inside B.tailed C.separate R.bot R.top a).2)

theorem excess : (C.perimeter : ℤ) ≤ D.border + 2*e := by
  have t := R.dense.size
  have := R.high
  unfold Box.border
  omega

end Room
end SquareHP.Rails.Size.Program.Cell
