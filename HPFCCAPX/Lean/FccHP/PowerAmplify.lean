module

public import FccHP.PowerRate

/-! Amplify every marking induced by decoding. All three hypotheses of Mix.from_first are now proved. -/
@[expose] public section
namespace FccHP.Power
open Expander Mix
variable {X I A : Type} {n a b t : ℕ}

def loss (s : ℕ) := (2*s^2)^2 * (6 + 4*(64*Mix.base))

variable [DecidableEq A] [Fintype A] (m : Menu A)
  (P Q : Equiv.Perm (Fin n × Fin degree))

abbrev rotation := regular (global n) P Q

theorem involution : Function.Involutive (rotation P Q) := regular_inv _ _ _

theorem amplify (hn : 0 < n) (pos : 0 < t) (C : Rule (Fin n) Tags A)
    (R : Fin n → Report Tags A t) :
    min 1 ((t:ℚ) * rate (baseGraph (rotation P Q) C) (decode (rotation P Q) R m)) ≤
      loss (Fintype.card A) * rate (powered (rotation P Q) C t) R := by
  let : NeZero (2*t-1) := ⟨by omega⟩
  let U := rotation P Q
  let f := decode U R m
  let u := violates U C f
  have rev : Function.Involutive U := involution P Q
  have h := from_first P Q (J := Length t) hn u t (2*(Fintype.card A:ℚ)^2)
    (refused U R C) (score U R f u)
    (support U R C f rev)
    (fun z => ⟨score_nonneg U R f u z,dominated U R f u z⟩)
    (first_bound U R m u rev pos)
  unfold u at h
  rw [mark_rate,reject_rate] at h
  apply h.trans_eq
  unfold loss K
  push_cast
  change (2*(Fintype.card A:ℚ)^2)^2 * rate (powered U C t) R * _ =
    _ * rate (powered U C t) R
  ring

omit [DecidableEq A] [Fintype A] in
theorem extends_assignment (C : Rule (Fin n) Tags A) (f : Fin n → A)
    (yes : ∀ e, (baseGraph (rotation P Q) C).holds f e) (z : Sample (Fin n) Tags t) :
    (powered (rotation P Q) C t).holds (truth (rotation P Q) f) z :=
  truthful _ (involution P Q) _ _ yes z

end FccHP.Power
