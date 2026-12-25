module

public import FccHP.ProtectCode

/-! The protected verifier accepts exactly encodings of valid inputs.
The recovery routine may reject, and any accepted output verifies. -/
@[expose] public section
namespace FccHP.Protect
variable {b t : ℕ}

def recognize (accept : Bits t → Bool) (r : Bits (length t)) :=
  let data := receiveArray t r
  let w := data.get
  accept w && decide (send w = r)

def recoverValid (accept : Bits t → Bool) (r : Bits (length t)) :=
  let data := receiveArray t r
  let w := data.get
  if accept w then some w else none

theorem recognized (pos : 0 < t) (accept : Bits t → Bool) (r : Bits (length t)) :
    recognize accept r = true ↔ ∃ w, accept w = true ∧ send w = r := by
  change (accept (receive t r) && decide (send (receive t r) = r)) = true ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨w,h,rfl⟩
  simp [roundtrip pos,h]

theorem safe {accept : Bits t → Bool} {r : Bits (length t)} {w : Bits t}
    (h : recoverValid accept r = some w) : accept w = true := by
  unfold recoverValid at h
  dsimp only at h
  split at h
  · obtain rfl := Option.some.inj h
    assumption
  contradiction

theorem recover_valid {accept : Bits t → Bool} {r c : Bits (length t)} (pos : 0 < t)
    (valid : recognize accept c = true) (few : 32*hammingDist c r < length t) :
    ∃ w, recoverValid accept r = some w ∧ accept w = true ∧ send w = c := by
  obtain ⟨w,ok,rfl⟩ := (recognized pos accept c).mp valid
  refine ⟨w,?_,ok,rfl⟩
  change (if accept (receive t r) then some (receive t r) else none) = _
  rw [receive_send pos few,ok]
  rfl

end FccHP.Protect
