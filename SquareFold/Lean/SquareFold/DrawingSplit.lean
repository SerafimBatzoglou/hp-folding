module

public import SquareFold.DrawingEven

/-! Split the low pivot and side switch just after the first left
step. That intermediate left site can be P. No rung is charged
there. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (point onArms)

def straight : Arm 1 1 False True :=
  excursion (a := 0) (k := 0) (by decide) (by decide) (by decide)
    (by decide) (by intros; omega) (by intros; omega)

variable {f : ℕ} {e R : ℤ} {M : ℤ → Prop}

def lowStart (he : 3 ≤ e) (ee : e%2=1) : Tile 7 3 1 e :=
  let t : Tile 6 3 e 1 :=
    pivot (h := 2) (t := (e-1)/2) (by omega) (by omega) (by decide)
      straight (by unfold flat; decide) (fun _ => trivial)
  t.flip (by unfold valid; decide) (by unfold valid; decide)

theorem low_prefix (he : 3 ≤ e) (ee : e%2=1) (room : 1+e < R) :
    Route 7 3 1 e R M 0 :=
  Route.one (lowStart he ee) (by unfold valid; decide) (by unfold valid; decide)
    room ⟨∅,le_rfl,by simp⟩

theorem side_prefix (hf : flat f) (b : east f) (he : 3 ≤ e) (ee : e%2=1)
    (room : 1+e < R) (y : M (R-e)) (oldY : M R) : Route f 1 1 e R M 1 := by
  let p := pair straight (short e (by omega) ee)
  apply via p hf (by unfold flat; decide) False.elim (fun _ => b)
    (fun _ => trivial) (by unfold east; omega) room (n := R+1)
  have hit : p.Earn (R+1) R M (R-e,R) := by
    refine ⟨?_,?_,?_,y,oldY,?_,?_,?_⟩
    all_goals simp only [onArms]
    all_goals try omega
    rw [p.right_place room le_rfl,p.right_place room (by omega),sub_self,
      show R-(R-e)=e by omega,p.right_finish,p.right_start]
    decide
  exact ⟨{(R-e,R)},by simp,by simpa using hit⟩

namespace Request
variable {D E U : ℕ} {d r : ℤ}

theorem low_change (h : Request D E U d e r R M) (od : D%2=1) (nz : U ≠ 0) :
    Produces 7 (flag U) d (e+r) R M 4 := by
  have := h.sizes
  have := h.xSize.parity
  have := h.room
  have a := low_prefix (e := e) (R := R) (M := M) (by omega) (by omega) (by omega)
  have q := slide (f := 3) (d := d-1) (e := r) (E := U) (R := R-1-e)
    (M := fun i => M (1+i)) (by unfold flat; decide) (by omega) (by omega)
    (by omega) (by omega) (by intro; decide) (by decide) (by omega) (by omega)
    (by rw [show 1+(R-1-e)=R-e by omega]; exact h.y)
    (by rw [show 1+(d-1)=d by omega]; exact h.x)
    (by rw [show 1+(R-1-e-r)=R-(e+r) by omega]; exact h.z)
  obtain ⟨j,hj,b⟩ := q
  have result := a.join b
  rw [show 1+(d-1)=d by omega,zero_add,show R-1-e-(d-1)-r=R-d-(e+r) by omega] at result
  exact ⟨j,hj,result⟩

def sideFlag (n : ℕ) := if n = 2 then 3 else 1

theorem side_change (h : Request D E U d e r R M) (hf : flat f) (b : east f)
    (od : D%2=1) (nz : U ≠ 0) :
    Produces f (sideFlag U) d (e+r) R M 4 := by
  have := h.sizes
  have := h.xSize.parity
  have := h.room
  have a := side_prefix hf b (e := e) (by omega) (by omega) (by omega) h.y h.oldY
  have q := link_route (d := d-1) (e := r) (f := 1) (g := sideFlag U) (R := R-1-e)
    (M := fun i => M (1+i)) (by unfold flat; decide)
    (by unfold flat sideFlag; split <;> decide) (by omega) (by omega)
    (by omega) (by omega) (fun _ => Or.inl (by decide))
    (by unfold east sideFlag; split <;> omega) (by omega)
    (by rw [show 1+(d-1)=d by omega]; exact h.x)
    (by rw [show 1+(R-1-e-r)=R-(e+r) by omega]; exact h.z)
  have result := a.join q
  rw [show 1+(d-1)=d by omega,show R-1-e-(d-1)-r=R-d-(e+r) by omega] at result
  exact pair_route result

end Request
end SquareFold.Drawing
