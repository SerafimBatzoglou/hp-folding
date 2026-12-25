module

public import FccHP.PowerSupport

/-! Express exact failure fractions for arbitrary indexed constraint systems. -/
@[expose] public section
namespace FccHP.Power
open Expander Mix
variable {X I A : Type} {n a b t : ℕ}

def rate [Fintype I] (G : Table.Network X I A) (f : X → A) :=
  ((G.bad f).card : ℚ) / Fintype.card I

theorem rate_nn [Fintype I] (G : Table.Network X I A) (f : X → A) :
    0 ≤ rate G f := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem rate_formula [Fintype I] (G : Table.Network X I A) (f : X → A) :
    rate G f = avg (fun i => if ¬ G.holds f i then 1 else 0) := by
  rw [avg,Fintype.expect_eq_sum_div_card,Finset.sum_boole]
  rfl

variable (P : Equiv.Perm (X × I)) [Fintype X] [Fintype I]

theorem mark_rate (C : Rule X I A) (f : X → A) :
    avg (mark (violates P C f)) = rate (baseGraph P C) f := by
  rw [rate_formula]
  apply congrArg avg
  funext e
  simp [mark,violates]

theorem reject_rate (C : Rule X I A) (R : X → Report I A t) :
    avg (flag (refused P R C)) = rate (powered P C t) R := by
  rw [rate_formula]
  apply congrArg avg
  funext e
  simp [flag,refused]

theorem size :
    Fintype.card (Sample X I t) = Fintype.card X * Fintype.card I^(2*t) * (2*t-1) := by
  simp only [Sample,Full,Walk,Length,Path,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]

end FccHP.Power
