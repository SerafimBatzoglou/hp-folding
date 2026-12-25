module

public import FccHP.VerifierRows

/-! The last live residue determines each protected bit. Unused blocks use the code of zero. -/
@[expose] public section
namespace FccHP.Verifier
open Iterate Protect
variable {V I X Y : Type} {n t N : ℕ}

def point (t : ℕ) (j : Fin (length t)) :=
  (finProdFinEquiv (m := 2^width t) (n := 2^width t)).symm j

def sampleAt (t : ℕ) (j : Fin (length t)) : Fin (prime t) :=
  Fin.ofNat _ (point t j).1.val

def encodeAt (t : ℕ) (j : Fin (length t)) (z : ZMod (prime t)) :=
  inner (if (point t j).1.val < prime t then
    Fin.castLE (fit t) ((order (prime t)).symm z) else 0) (point t j).2

theorem send_eq (w : Bits t) (j : Fin (length t)) :
    send w j = encodeAt t j (subtotal w (sampleAt t j) t) := by
  rw [finish]
  change inner (padded (fit t) w (point t j).1) (point t j).2 = _
  by_cases h : (point t j).1.val < prime t
  · have e : sampleAt t j = ⟨_,h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
    simp [encodeAt,e,padded,h]
  simp [encodeAt,padded,h]

abbrev End (t : ℕ) := Fin (length t) × ZMod (prime t)

def emit (cell : Cell t (prime t) → V) (bit : Fin (length t) → V)
    (s : End t) : Rule V :=
  Rule.two (cell (sampleAt t s.1,Fin.last t,s.2)) (bit s.1)
    (fun b r => decide (b = true → r = encodeAt t s.1 s.2))

variable (cell : Cell t (prime t) → V) (bit : Fin (length t) → V) (f : V → Bool)

theorem emit_iff (j : Fin (length t)) (z : ZMod (prime t)) :
    (emit cell bit (j,z)).Holds f ↔
      (f (cell (sampleAt t j,Fin.last t,z)) = true → f (bit j) = encodeAt t j z) :=
  ⟨of_decide_eq_true,decide_eq_true⟩

theorem output_iff (w : Bits t) (e : f ∘ cell = table (prime t) w) :
    (∀ s, (emit cell bit s).Holds f) ↔ f ∘ bit = send w := by
  have g (j : Fin (length t)) (z : ZMod (prime t)) :
      f (cell (sampleAt t j,Fin.last t,z)) = true ↔ subtotal w (sampleAt t j) t = z := by
    have eq := congrFun e (sampleAt t j,Fin.last t,z)
    change f (cell (sampleAt t j,Fin.last t,z)) = decide (subtotal w (sampleAt t j) t = z) at eq
    rw [eq,decide_eq_true_eq]
  constructor
  · intro h
    funext j
    rw [send_eq]
    exact (emit_iff cell bit f j _).mp (h _) ((g _ _).mpr rfl)
  rintro h ⟨j,z⟩
  apply (emit_iff cell bit f j z).mpr
  intro ok
  rw [← (g _ _).mp ok,← send_eq]
  exact congrFun h j
end FccHP.Verifier
