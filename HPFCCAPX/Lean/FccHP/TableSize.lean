module

public import FccHP.TableReduce

/-! Linear size at each fixed alphabet and exact multiplicities before regrouping. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {V I A : Type}

namespace Network
variable (G : Network V I A) (p : Pins V A)

variable [Fintype A] [DecidableEq A] [Fintype I]

def multiplicity (s : ℕ) := 12*2^(3*(s+s+s*s))
def overhead (s : ℕ) := 2^s + 2^(s*s) + 5*multiplicity s

theorem queries : Fintype.card (Check I A) = Fintype.card I * multiplicity (Fintype.card A) := by
  rw [Fintype.card_prod,count]; rfl

theorem constraints : Fintype.card (Edges I A) =
    Fintype.card I * multiplicity (Fintype.card A) * 4 := by
  rw [Fintype.card_prod,queries,Fintype.card_fin]

variable [Fintype V]

theorem vertices : Fintype.card (Out V I A) =
    Fintype.card V * 2^Fintype.card A + Fintype.card I * 2^(Fintype.card A*Fintype.card A) +
    Fintype.card I * multiplicity (Fintype.card A) := by
  rw [Fintype.card_sum,queries,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fun,Fintype.card_prod,ZMod.card]

theorem linear : Fintype.card (Out V I A) + Fintype.card (Edges I A) ≤
    overhead (Fintype.card A) * (Fintype.card V + Fintype.card I) := by
  rw [vertices,constraints,overhead]
  generalize 2^Fintype.card A = a
  generalize 2^(Fintype.card A*Fintype.card A) = b
  generalize multiplicity (Fintype.card A) = c
  nlinarith [Nat.zero_le (a*Fintype.card I),Nat.zero_le (b*Fintype.card V),
    Nat.zero_le (c*Fintype.card V)]

end Network

end FccHP.Table
