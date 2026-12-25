module

public import SquareFold.SwitchColumn

/-! Compute the unreduced price of a row directly from the partner
list before rotating or assigning centers. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β : Type} {L : List (α ⊕ β)}

def mass (single : β → Bool) (y : β) : ℤ := if single y then 1 else 2

theorem prices (single : β → Bool) (v : List (Slot α β)) :
    tally v (countMark ∘ stamp single) = ((v.filterMap Slot.partner).length:ℤ) ∧
    tally v (raw ∘ stamp single) =
      tally (v.filterMap Slot.partner) (mass single) + 2*((v.filterMap Slot.partner).length:ℤ) := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons x v ih =>
    obtain ⟨a,c⟩ := ih
    change countMark (stamp single x) + tally v _ = _ ∧ raw (stamp single x)+tally v _ = _
    rw [a,c,List.filterMap_cons,stamp]
    cases x.partner with
    | none => simp [raw,countMark]
    | some y =>
      simp only [raw,countMark,Option.map_some,Option.isSome_some,↓reduceIte,
        Option.getD_some,face,List.length_cons,Nat.cast_add,Nat.cast_one]
      have e (l : List β) :
          tally (y::l) (mass single) = mass single y + tally l (mass single) := rfl
      rw [e,mass]
      split <;> omega

theorem row_price (single : β → Bool) (h : 0 < net L) :
    tally (row L) (countMark ∘ stamp single) = ((ys L).length:ℤ) ∧
    tally (row L) (raw ∘ stamp single) = tally (ys L) (mass single) + 2*((ys L).length:ℤ) := by
  obtain ⟨m,z⟩ := (rows h).2
  have q := prices single (row L)
  rw [← z,List.length_rotate,tally_rotate] at q
  exact q

end SquareFold.Alignment
