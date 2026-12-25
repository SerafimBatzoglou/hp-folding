module

public import SquareHP.Margin
public import SquareHP.WallRoom
import Mathlib.Tactic.Linarith

/-! Apply the trim estimates to the generated word at the manuscript scale.
    The wall uses relative error in S. -/
@[expose] public section
namespace SquareHP

structure Box.Filled (D : Box) (T : Set Site) (z d : ℤ) : Prop where
  width : z-d < D.width ∧ D.width < z+d
  height : z-d < D.height ∧ D.height < z+d
  full : ∀ x, D.Trim (2*d) x → x ∈ T

namespace Rails.Size
open Scan
variable (s : Size)

def K : ℤ := 10^40*((s.m : ℤ)+1)^20

theorem large_K : 100 ≤ s.K := by
  have a := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1)
    (show 1 ≤ (s.m:ℤ)+1 by omega) 20
  rw [one_pow] at a
  unfold K
  omega

theorem weight_margin : 100 ≤ s.wNat ∧ 10000*s.ordinaryMass ≤ (s.wNat : ℤ) := by
  have h : (1 : ℤ) ≤ ((s.groups:ℤ)+1)^2 := by
    simpa using pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1)
      (show 1 ≤ (s.groups:ℤ)+1 by omega) 2
  have p := s.mass_pos
  have m := mul_le_mul_of_nonneg_left h (show 0 ≤ 10000*s.ordinaryMass by omega)
  refine ⟨s.big,?_⟩
  unfold wNat scaleW
  omega

namespace Program.Cell.Room
variable {s} {B : s.Program} {f : Fold B.schedule.tape.word}
  {C : B.Cell f} {D : Box} {m : ℕ} {z e : ℤ} (R : C.Room D m z e)
include R

theorem filled (p : Precision s.K z s.wNat) (le : 5*e ≤ 6*(s.wNat:ℤ)) :
    Budget C.value C.contour D (margin s.K z) ∧ D.Filled C.region z (margin s.K z) := by
  obtain ⟨b,u,v,h,g⟩ := R.precise p le
  exact ⟨b,⟨u,v⟩,⟨h,g⟩,fun x a => (C.trimmed b a).2.2⟩

end Program.Cell.Room

namespace Plan
variable (P : Plan)

/-- Only lower scaling and radius bounds are used in the trim proof.
    The choice of movements remains free. -/
structure Scaled : Prop where
  scale : 100*P.size.K^2*(P.size.wNat:ℤ) ≤ P.Z
  mobile : ∀ j, j < P.size.groups → P.Z ≤ 2*P.radii j ∧ 2*P.radii j ≤ 44*P.Z

def allowance : ℤ := P.rise + P.size.ordinaryMass + 4
def cut (l j : ℕ) := margin P.size.K (P.z l j)

theorem allowance_bound : 5*P.allowance ≤ 6*(P.size.wNat:ℤ) := by
  have := P.size.weight_margin
  unfold allowance rise
  omega

namespace Scaled
variable {P} (H : P.Scaled) {l j : ℕ} (h : Program.Block l)
include H

include h in
theorem radius (p : j < P.size.countF l) :
    P.Z ≤ P.z l j ∧ P.z l j ≤ 75*P.Z := by
  rcases h with rfl|rfl|rfl
  · simp only [z,↓reduceIte]
    omega
  · have q := H.mobile j p
    change P.Z ≤ 2*P.radii j ∧ 2*P.radii j ≤ 75*P.Z
    omega
  · change P.Z ≤ 75*P.Z ∧ 75*P.Z ≤ 75*P.Z
    omega

theorem precision {n : ℕ} (u : P.Z ≤ n) : Precision P.size.K n P.size.wNat :=
  ⟨P.size.large_K,by have := P.size.big; omega,H.scale.trans (Int.ofNat_le.mpr u)⟩

theorem wall_precise : Precision P.size.K P.S P.size.wNat := by
  apply H.precision
  unfold S
  omega

include h in
theorem active_precise (p : j < P.size.countF l) :
    Precision P.size.K (P.z l j) P.size.wNat :=
  H.precision (H.radius h p).1

include h in
theorem active_bounds (p : j < P.size.countF l) :
    0 < P.cut l j ∧ P.size.ordinaryMass + 3 ≤ P.cut l j ∧ 400*P.cut l j ≤ P.z l j := by
  have g := (H.active_precise h p).sizes
  have := P.size.weight_margin
  unfold cut
  omega

variable (f : Fold P.word) (low : 672*(P.size.ceiling-f.score) < P.size.mobile)

theorem wall {x y : P.program.Entry f} (U : P.program.Brackets f x y) :
    ∃ D, (U.wall low).Room D 1 P.S (P.size.ordinaryMass+2) ∧
      Budget (U.wall low).value (U.wall low).contour D (margin P.size.K P.S) ∧
      D.Filled (U.wall low).region P.S (margin P.size.K P.S) := by
  obtain ⟨D,R⟩ := P.wall_room f low U
  have := P.size.weight_margin
  exact ⟨D,R,R.filled H.wall_precise (by omega)⟩

end Scaled

namespace Trigger
variable {P} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {l j i a : ℕ} {h : Program.Block l} {r : Fin 5} (T : P.Trigger f low h j i a r)
include T

theorem filled (scale : P.Scaled) {b : ℕ} (off : b ≤ 2)
    (choice : (b = 0 ∧ r = 1) ∨ (b = 2 ∧ r = 3)) :
    let C := P.program.localCell f low h T.held.1 off
    ∃ D, C.Room D (l+r.val) (P.z l j) P.allowance ∧
      Budget C.value C.contour D (P.cut l j) ∧
      D.Filled C.region (P.z l j) (P.cut l j) := by
  have := scale.active_bounds h T.valid
  obtain ⟨D,R⟩ := T.near off choice (by omega)
  exact ⟨D,R,R.filled (scale.active_precise h T.valid) P.allowance_bound⟩

theorem matching (scale : P.Scaled) {o : Fin 5}
    (rows : (o = 0 ∧ r = 1) ∨ (o = 4 ∧ r = 3)) :
    (P.program.grid f low h o).Holds i (P.place l a) := by
  have := scale.active_bounds h T.valid
  exact T.recovered rows (by omega)

end Trigger
end Plan
end Rails.Size
end SquareHP
