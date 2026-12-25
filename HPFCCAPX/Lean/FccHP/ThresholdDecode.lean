module

public import FccHP.ThresholdTolerance

/-! Translate a rational optimization factor into the integral approximation interface without rounding. -/
@[expose] public section
namespace FccHP.Threshold
open Verifier Protect
variable {X : Type} {k n i j x y z V : ℕ} {R A : ℚ}

variable {a b c d u v : ℚ}

def Allowed {w : Word} (f : Fold w) (Q : ℚ) := (optimum w:ℚ) ≤ Q*f.score

theorem represent (h : 1 < R) :
    ∃ a b : ℕ, 0 < b ∧ R - 1 = (a:ℚ) / b := by
  have e : 0 < (R-1).num := Rat.num_pos.mpr (sub_pos.mpr h)
  refine ⟨(R-1).num.toNat,(R-1).den,(R-1).den_pos,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg e.le,Rat.num_div_den]

theorem integral {w : Word} (f : Fold w) (p : 1 < R) (q : R-1 ≤ 2*small i)
    (r : Allowed f R) : ∃ a b, Approx f a b ∧ 2^i*a ≤ 2*b := by
  obtain ⟨a,b,h,e⟩ := represent p
  have g : (0:ℚ) < b := by positivity
  refine ⟨a,b,⟨h,?_⟩,?_⟩
  · have ep : (b:ℚ)*R = b + a := by
      rw [eq_div_iff g.ne'] at e
      linarith
    unfold Allowed at r
    have z := mul_le_mul_of_nonneg_left r g.le
    rw [← mul_assoc,ep] at z
    exact_mod_cast z
  rw [e,small,← mul_div_assoc,mul_one,div_le_div_iff₀ g (by positivity),mul_comm (a:ℚ)] at q
  exact_mod_cast q

namespace Problem
variable {P : Problem X}

def Transfer (P : Problem X) (R Q : ℚ) (limit : ℕ) :=
  ∃ (word : Word) (decode : (ℕ → Site) → X),
    word.length ≤ limit ∧
    ∀ f : Fold word,
      P.valid (decode f.coord) = true ∧ (Allowed f Q → P.Good R (decode f.coord))

theorem convert (a : P.Reduction R i j) (p : 1 < A) (q : A-1 ≤ 2*small i) :
    P.Transfer R A j := by
  obtain ⟨word,decode,sz,h⟩ := a
  refine ⟨word,decode,sz,fun f => ⟨(h f).1,?_⟩⟩
  intro g
  obtain ⟨x,y,r,z⟩ := integral f p q g
  exact (h f).2 x y r z

end Problem
end FccHP.Threshold
