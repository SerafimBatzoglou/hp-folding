module
public import TriAPX.Incident

/-! Signed time shift across the chosen corner, valid through the
cyclic wrap and for either direction of traversal. -/
@[expose] public section
namespace TriAPX

theorem before_succ : ∀ j : Ray, before j + 1 = j := by decide +kernel

namespace Stops
variable {C : Circuit} {E R d : ℤ} (W : Stops C R d)

structure Shift (q : ℕ) (i : Ray) (τ : ℤ) : Prop where
  small : |τ| ≤ 85000*d
  align : ∀ x : ℤ, C.atTime ((q : ℤ)+x) = C.atTime ((W.time i : ℤ)+(τ+x))

theorem gap_clock (j : Ray) (x : ℤ) :
    C.atTime ((W.time j : ℤ)+(W.gap j+x)) = C.atTime ((W.time (j+1) : ℤ)+x) := by
  rw [gap]
  split
  · rw [show (W.time j : ℤ)+(W.time (j+1)-W.time j+C.len+x) =
      (W.time (j+1) : ℤ)+x+C.len by omega,C.period]
  congr 1
  omega

theorem located_time {q : ℕ} {j : Ray} {t : ℤ} (loc : W.OnPart q j t) (x : ℤ) :
    C.atTime ((q : ℤ)+x) = C.atTime ((W.time j : ℤ)+(t+x)) := by
  rw [←add_assoc,←loc.1,liftTime]
  split
  · rw [add_right_comm (q : ℤ),C.period]
  rfl

theorem corner_shift (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    {q : ℕ} (hq : q < C.len) {i : Ray}
    (close : gauge (C.p q - W.start i) ≤ 8*(E+10000*d)+E) :
    ∃ τ, W.Shift q i τ := by
  obtain ⟨j,t,loc⟩ := W.locate hq
  have tr := W.track s per j _ _ loc.2.2.2.1 loc.2.2.2.2
  rcases W.elapsed s per close tr with ⟨rfl,a⟩|⟨rfl',a⟩
  · exact ⟨t,a,W.located_time loc⟩
  refine ⟨t-W.gap j,a,fun x => ?_⟩
  rw [rfl',←W.gap_clock,W.located_time loc]
  congr 2
  omega

namespace Shift
variable {W} {q : ℕ} {i : Ray} {τ : ℤ} (h : W.Shift q i τ)
include h

theorem reverse_align (x : ℤ) :
    C.atTime ((q : ℤ)-x) =
      C.atTime ((W.time (before i) : ℤ)+(W.gap (before i)+τ-x)) := by
  rw [sub_eq_add_neg,h.align,sub_eq_add_neg,add_assoc (W.gap _),W.gap_clock,before_succ]

end Shift
end Stops
end TriAPX
