module

public import FccHP.CompareWeights

/-! Turn the separate walk and comparison costs into bounds against a single failure fraction. -/
@[expose] public section
namespace FccHP.Compare
open Expander Mix Power Normalize
variable {V X I J A : Type} {m n N t : ℕ}

variable (S : Source V A m N)

variable [DecidableEq V] [DecidableEq A] (H : Channel A)

def mainGraph (t : ℕ) : Table.Network (Node m N) (Main m N t) (Report Tags A t) where
  left e := .inl ((poweredGraph S t).left e.1)
  right e := .inl ((poweredGraph S t).right e.1)
  test e := (poweredGraph S t).test e.1

variable (w : Assignment A m N t)

theorem repeat_main (pos : 0 < t) :
    rate (mainGraph S t) w = rate (poweredGraph S t) (reports w) := by
  let : NeZero t := ⟨pos.ne'⟩
  rw [rate_formula,rate_formula,avg_prod]
  apply congrArg avg
  funext i
  exact avg_const (X := Fin t) (if ¬ (poweredGraph S t).holds (reports w) i then 1 else 0)

theorem bound_main (pos : 0 < t) (h : 0 < N) (le : N ≤ m) :
    rate (poweredGraph S t) (reports w) ≤ 2*rate (network S H t) w := by
  obtain ⟨p,q,_,_⟩ := weights pos h le
  have k : ((mainGraph S t).bad w).card ≤ 1*((network S H t).bad w).card := by
    rw [one_mul]
    exact Finset.card_le_card_of_injOn Sum.inl
      (fun _ he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩)
      Sum.inl_injective.injOn
  rw [← repeat_main S w pos]
  have a := compare_ratio (by omega) p k q
  rw [one_mul,Nat.cast_ofNat] at a
  exact a

theorem bound_check (pos : 0 < t) (h : 0 < N) (le : N ≤ m) :
    rate (checkGraph S H t) w ≤ 5*rate (network S H t) w := by
  obtain ⟨p,_,q,_⟩ := weights pos h le
  have k : ((checkGraph S H t).bad w).card ≤ 1*((network S H t).bad w).card := by
    rw [one_mul]
    exact Finset.card_le_card_of_injOn Sum.inr
      (fun _ he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩)
      Sum.inr_injective.injOn
  have a := compare_ratio (by omega) p k q
  rw [one_mul,Nat.cast_ofNat] at a
  exact a

end FccHP.Compare
