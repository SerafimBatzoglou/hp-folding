module

public import HP3D.SixRealized

/-! Control the width slack, the missing prism area, and the unused transverse area in terms of the single HP reserve P. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts Pads
noncomputable section
namespace Sweep

variable {t : Sample} {B L P W w s : ℕ} {f : Bool} {b : Gaps} {F : FaceRows (Fin t.n) t}

theorem Setup.dim (h : Setup F f B L P W w s b) :
    W ≤ L ∧ w ≤ B ∧ t.n+7 ≤ P ∧ s ≤ P ∧ t.span ≤ P ∧ L+2*P=B ∧ w ≤ W+P := by
  let i : Fin t.n := ⟨0,t.pos⟩
  have a := (h.widths i).1
  rw [← (F.panel i).width] at a
  have d := a.trans (ceiling _)
  rw [t.size_part (F.panel i).fits,h.length] at d
  have u := h.scale.layout
  have y := h.scale.budget
  have z := h.scale.room
  have := h.scale.shifts
  omega

theorem Setup.size (h : Setup F f B L P W w s b) :
    t.n*W ≤ MaskRows.size F ∧ MaskRows.size F ≤ t.n*w := by
  have a := sum_le_sum (s:=univ) (fun i _ => (h.widths i).1)
  have d := sum_le_sum (s:=univ) (fun i _ => (show (F.panel i).line.len ≤ w by
    have := (h.widths i).2; omega))
  simpa [MaskRows.size] using And.intro a d

theorem Setup.deficit (h : Setup F f B L P W w s b) {I : Finset (Fin t.n)}
    (c : I.card+1=t.n) : MaskRows.deficit F I s W ≤ 2*(t.n*P)+B := by
  let d := (MaskRows.grid s W).card
  have a : d=W-s := by unfold d MaskRows.grid; rw [Int.card_Ico]; omega
  have y := h.dim
  have k := Nat.mul_le_mul_left t.n (show w ≤ d+2*P by omega)
  have j : t.n*d=I.card*d+d := by simpa [add_mul] using congrArg (· * d) c.symm
  have q : d ≤ B := by omega
  have e := h.size.2
  rw [mul_add,mul_left_comm t.n 2,j] at k
  change MaskRows.size F-I.card*d ≤ _
  omega

theorem rim {G : FaceRows (Fin t.n) t} {c : Gaps} {g : Bool}
    (h : Setup F f B L P W w s b) (j : Setup G g B L P W w s c) :
    Prism.rim w t.n F G ≤ 132*(B:ℝ) + 39*t.n*P := by
  have a := h.dim
  have x := h.size.1
  have y := j.size.1
  have z := Nat.mul_le_mul_left t.n (show w ≤ W+P by omega)
  rw [mul_add,mul_comm t.n w] at z
  have u : ((2*(w*t.n)-(MaskRows.size F+MaskRows.size G):ℕ):ℝ) ≤ 2*(t.n:ℝ)*P := by
    exact_mod_cast (show 2*(w*t.n)-(MaskRows.size F+MaskRows.size G) ≤ 2*t.n*P by
      rw [mul_assoc]; omega)
  have q : (w:ℝ) + t.n ≤ 2*B := by exact_mod_cast (show w+t.n ≤ 2*B by omega)
  unfold Prism.rim
  linarith only [u,q]

end Sweep
end

end Tiles

end HP3D.Profile.Runs
