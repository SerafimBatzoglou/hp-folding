module
public import TriAPX.PatchPhase

/-! Read a direction from two samples of the registered window. The
20E interval is short enough to stay in the window and long enough
to distinguish the three possible values of each coordinate. -/
@[expose] public section
namespace TriAPX

def quantize (E x : ℤ) : ℤ := if 10*E < x then 1 else if x < -10*E then -1 else 0

def readStep (E : ℤ) (z : Site) : Site := (quantize E z.1,quantize E z.2)

theorem read_correct {z v : Site} {E : ℤ} (step : v ∈ dirs)
    (err : gauge (z - scaleSite (20*E) v) < 5*E) : readStep E z = v := by
  have a := gauge_le.mp (le_refl (gauge (z - scaleSite (20*E) v)))
  have coord {x y : ℤ} (lo : -1 ≤ y) (hi : y ≤ 1)
      (p : -(5*E) < x-20*E*y) (q : x-20*E*y < 5*E) : quantize E x = y := by
    rcases (show y = -1 ∨ y = 0 ∨ y = 1 by omega) with rfl|rfl|rfl <;>
      simp [quantize] at p q ⊢ <;> split_ifs <;> omega
  have u := gauge_le.mp (gauge_dir step)
  simp only [Prod.fst_sub,Prod.snd_sub,scaleSite] at a err
  exact Prod.ext (coord u.1.1 u.1.2 (by omega) (by omega))
    (coord u.2.1.1 u.2.1.2 (by omega) (by omega))

theorem read_window {E R d : ℤ} (s : Scale E R d) :
    RoofTime R (R/2) ∧ RoofTime R (R/2 + 20*E) := by
  have := s.sizes
  exact ⟨RoofTime.half (by omega),by unfold RoofTime; rw [abs_eq_max_neg]; omega⟩

def rayId (v : Site) : Ray :=
  if v = vec 0 then 0 else if v = vec 1 then 1 else if v = vec 2 then 2 else
  if v = vec 3 then 3 else if v = vec 4 then 4 else 5

theorem rayId_vec : ∀ i : Ray, rayId (vec i) = i := by decide +kernel

namespace Circuit
variable (C : Circuit)

def ahead (q : ℕ) (E R : ℤ) :=
  readStep E (C.atTime ((q : ℤ)+(R/2+20*E)) - C.atTime ((q : ℤ)+R/2))

def behind (q : ℕ) (E R : ℤ) :=
  readStep E (C.atTime ((q : ℤ)-(R/2+20*E)) - C.atTime ((q : ℤ)-R/2))

def readCorners (q : ℕ) (E R : ℤ) : Ray × Ray :=
  (rayId (-(C.ahead q E R + C.behind q E R)),rayId (-C.behind q E R))

end Circuit

namespace Stops.Shift
variable {C : Circuit} {E R d τ : ℤ} {W : Stops C R d} {q : ℕ} {i : Ray}
  (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
  (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) (h : W.Shift q i τ)
include s per mass h

theorem read_forward : C.ahead q E R = W.side i := by
  obtain ⟨a,b⟩ := read_window s
  have e := h.roof s per mass a b
  rw [add_sub_cancel_left,sub_add_eq_sub_sub] at e
  exact read_correct (side_dir _ _ (W.neighbors s per i)) e

theorem read_backward : C.behind q E R = -W.side (before i) := by
  obtain ⟨a,b⟩ := read_window s
  have e := h.reverse_roof s per mass a b
  have flip : scaleSite (R/2-(R/2+20*E)) (W.side (before i)) =
      scaleSite (20*E) (-W.side (before i)) := by
    simp [scaleSite]
  rw [flip,sub_add_eq_sub_sub] at e
  have neg : ∀ v ∈ dirs, -v ∈ dirs := by decide +kernel
  exact read_correct (neg _ (side_dir _ _ (W.neighbors s per (before i)))) e

theorem read_exact : C.readCorners q E R = (W.dir i,W.dir (i+1)) := by
  have table : ∀ j k l : Ray, NextRay j k → NextRay k l → j ≠ l →
      -(vec l-vec k + -(vec k-vec j)) = vec k ∧ - -(vec k-vec j) = vec l := by
    decide +kernel
  have a := W.neighbors s per (before i)
  rw [before_succ] at a
  have ne : W.dir (before i) ≠ W.dir (i+1) :=
    W.dir.injective.ne ((show ∀ j : Ray, before j ≠ j+1 by decide +kernel) i)
  have r := table _ _ _ a (W.neighbors s per i) ne
  rw [Circuit.readCorners,h.read_forward s per mass,h.read_backward s per mass,side,side,
    before_succ,r.1,r.2,rayId_vec,rayId_vec]

end Stops.Shift
end TriAPX
