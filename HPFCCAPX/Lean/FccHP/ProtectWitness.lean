module

public import FccHP.ProtectOuter

/-! Concatenate polynomial evaluation with binary inner products. The
field numbering is explicit input to both the encoder and the decoder. -/
@[expose] public section
namespace FccHP.Protect
variable {K : Type} [Field K] [DecidableEq K] {b t : ℕ}
  {number : Symbol b ≃ K} {w : Bits t} {r : Binary b}

def message (K : Type) [Field K] (w : Bits t) (i : Fin t) : K := if w i then 1 else 0

def symbols (number : Symbol b ≃ K) (w : Bits t) : Stream b :=
  fun j => number.symm (samples number (message K w) j)

def encode (number : Symbol b ≃ K) (w : Bits t) := concat (symbols number w)

def noisy (number : Symbol b ≃ K) (r : Binary b) : Fin (2^b) → K :=
  fun i => number (read r i)

theorem noisy_dist (number : Symbol b ≃ K) (w : Bits t) (r : Binary b) :
    hammingDist (samples number (message K w)) (noisy number r) =
      hammingDist (symbols number w) (read r) := by
  rw [distance_sum,distance_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [noisy,symbols,ne_eq,Equiv.symm_apply_eq]
  rfl

def decode (number : Symbol b ≃ K) (t : ℕ) (r : Binary b) : Bits t :=
  let c := correct number t (2^b/8) (noisy number r)
  fun i => decide (c i ≠ 0)

theorem recover (pos : 0 < t) (space : 4*t ≤ 2^b)
    (few : 32*hammingDist (encode number w) r < 2^b*2^b) :
    decode number t r = w := by
  have h : hammingDist (samples number (message K w)) (noisy number r) ≤ 2^b/8 := by
    rw [noisy_dist]
    exact read_bound few
  unfold decode
  rw [correct_eq pos (by omega) h]
  funext i
  cases e : w i <;> simp [message,e]

def verified (number : Symbol b ≃ K) (t : ℕ) (accept : Bits t → Bool) (r : Binary b) :=
  let w := decode number t r
  if accept w then some w else none

theorem verified_ok {accept : Bits t → Bool} (pos : 0 < t) (space : 4*t ≤ 2^b)
    (few : 32*hammingDist (encode number w) r < 2^b*2^b) (ok : accept w = true) :
    verified number t accept r = some w := by simp [verified,recover pos space few,ok]

end FccHP.Protect
