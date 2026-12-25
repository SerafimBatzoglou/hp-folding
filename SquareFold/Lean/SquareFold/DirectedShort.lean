module

public import SquareFold.DrawingPass
public import SquareFold.DrawingOdd

/-! Physical routes for the unit advances used by the directed
replay. On a one-step side the two consecutive sites are covalently
linked. Only a longer opposite side contributes a same-arm contact. -/
@[expose] public section
namespace SquareFold.Directed
open SquareHP Rung Drawing
open Rung.Layer (point)

variable {f : ℕ} {e R : ℤ} {M : ℤ → Prop}

theorem both_short (h : flat f) (room : 1+1 < R) (x : M 1) (y : M (R-1)) :
    Produces f 3 1 1 R M 2 :=
  single_route (via (pair straight straight) h (by unfold flat; decide) False.elim False.elim
    (fun _ => trivial) (fun _ => trivial) room
    ((pair straight straight).basic (n := R+1) room (by omega) x y))

theorem short_long (h : flat f) (a : east f) (l : 3 ≤ e) (p : e%2=1)
    (room : 1+e < R) (u : M 0) (v : M R) (x : M 1) (y : M (R-e)) :
    Route f 1 1 e R M (1+point (R-1-e)) := by
  let t := pair straight (short e (by omega) p)
  have q := t.pays_switch (n := R+1) room (by omega) u v x y
  rw [show point e=1 by unfold point; split <;> omega,show point 1=0 by decide] at q
  exact via t h (by unfold flat; decide) False.elim (fun _ => a)
    (fun _ => trivial) (by unfold east; omega) room q

theorem side_double (h : flat f) (a : east f) (l : 3 ≤ e) (p : e%2=1)
    (room : 1+(e+2) < R) (u : M 0) (v : M R) (x : M 1) (y : M (R-e)) (z : M (R-(e+2))) :
    Produces f 6 1 (e+2) R M 6 := by
  have t := short_long h a l p (by omega) u v x y
  have g : flat 1 := by unfold flat; decide
  have w : west 1 := by decide
  have b : (2:ℤ) ≠ 2 → east 1 := by simp
  have xx : M (1+0) := by simpa using x
  have zz : M (1+(R-1-e-2)) := by rwa [show 1+(R-1-e-2)=R-(e+2) by omega]
  have q : Route 1 6 0 2 (R-1-e) (fun i => M (1+i)) (point (R-1-e-2)) :=
    .one (turn g w b le_rfl (by decide)) t.ends.2 (Or.inr (Or.inl rfl)) (by omega)
      (turn_pays (M := fun i => M (1+i)) g w b le_rfl (by decide) xx zz)
  have r := t.join q
  rw [show point (R-1-e)=1 by unfold point; split <;> omega,add_zero,
      show R-1-e-2 = R-1-(e+2) by omega] at r
  exact ⟨2,rfl,r⟩

theorem short_pivot (l : 3 ≤ e) (p : e%2=1) (room : 1+e < R)
    (x : M 1) (y : M (R-e)) :
    Route 7 3 1 e R M (point (R-1-e)) :=
  Route.basic (lowStart l p) (Or.inr (Or.inr rfl)) (Or.inl (by decide))
    (Or.inl (by decide)) room x y

end SquareFold.Directed
