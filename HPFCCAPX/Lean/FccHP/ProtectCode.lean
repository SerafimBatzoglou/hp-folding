module

public import FccHP.ProtectPrime
public import FccHP.ProtectPadding

/-! No field is supplied to the final codec. It searches a bounded
prime interval and uses the standard residues as the numbering. -/
@[expose] public section
namespace FccHP.Protect
variable {b t : ℕ}

instance chosen_prime (t : ℕ) : Fact (prime t).Prime := ⟨(prime_info t).1⟩

theorem fit (t : ℕ) : prime t ≤ 2^width t := (prime_info t).2.2

def length (t : ℕ) := 2^width t*2^width t

theorem length_bound (h : 0 < t) : length t ≤ 64*t^2 :=
  (Nat.mul_le_mul (width_bounds h).2 (width_bounds h).2).trans_eq (by ring)

def send (w : Bits t) : Bits (length t) := concat (padded (fit t) w)

def receiveArray (t : ℕ) (r : Bits (length t)) : _root_.Vector Bool t :=
  let y := unpack (fit t) (read r)
  let data := correctedArray (order (prime t)) t (2^width t/8) y
  _root_.Vector.ofFn (fun i => decide (data.get i ≠ 0))

def receive (t : ℕ) (r : Bits (length t)) : Bits t := (receiveArray t r).get

theorem receive_eq (t : ℕ) (r : Bits (length t)) :
    receive t r = fun i => decide (correct (order (prime t)) t (2^width t/8)
      (unpack (fit t) (read r)) i ≠ 0) := by
  funext i
  simp [receive,receiveArray,_root_.Vector.get]
  rfl

theorem receive_send {w : Bits t} {r : Bits (length t)} (pos : 0 < t)
    (few : 32*hammingDist (send w) r < length t) : receive t r = w := by
  have h := (unpack_bound (fit t) w (read r)).trans (read_bound few)
  rw [receive_eq,correct_eq pos (fits pos) h]
  funext i
  cases e : w i <;> simp [message,e]

theorem length_pos (t : ℕ) : 0 < length t := by unfold length; positivity

theorem roundtrip (pos : 0 < t) (w : Bits t) : receive t (send w) = w :=
  receive_send pos (by simpa using length_pos t)

theorem injective (pos : 0 < t) : Function.Injective (send (t := t)) :=
  Function.LeftInverse.injective (roundtrip pos)

end FccHP.Protect
