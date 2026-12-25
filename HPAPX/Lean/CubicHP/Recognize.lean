module

public import CubicHP.WitnessCode

/-! Recognize precisely encodings of passing witnesses by decoding,
    checking the source candidate and re-encoding the bits. -/
@[expose] public section
namespace CubicHP.Witness
open Polynomial Clause Constraint

variable {d t : ℕ} (C : Codec d t)

def check (accept : Assignment d → Bool) (y : Assignment t) :=
  let b := C.decode y
  accept b && decide (C.encode b = y)

theorem exact_decode (pos : 0 < t) (b : Assignment d) :
    C.decode (C.encode b) = b := by
  apply C.correct
  simpa [distance] using pos

theorem check_iff (pos : 0 < t) (accept : Assignment d → Bool) (y : Assignment t) :
    check C accept y = true ↔ ∃ b, accept b = true ∧ y = C.encode b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_,h.1,h.2.symm⟩
  · rintro ⟨b,ok,rfl⟩
    rw [exact_decode C pos]
    exact ⟨ok,rfl⟩

variable {J : ℕ} {dims : Fin J → ℕ} {W : Type}
  (I : Threshold.Instance W) (pos : ∀ i, 0 < dims i)
  (unpack : ∀ i, Assignment (dims i) → W)

noncomputable def verify (u v : ℕ) (i : Fin J) :=
  check (witnessCode (pos i)) (fun b => I.test u v i.val (unpack i b))

theorem verify_iff (u v : ℕ) (i : Fin J) (y : Assignment (length (dims i))) :
    verify I pos unpack u v i y = true ↔
      encoded I (fun j => witnessCode (pos j)) unpack u v i y :=
  check_iff _ (length_pos _) _ _

end CubicHP.Witness
