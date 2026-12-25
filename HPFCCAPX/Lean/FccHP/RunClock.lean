module

public import FccHP.RunBand

/-! Translate the cyclic packet tag into an absolute level on the board. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits : ℕ} {pos : 0 < bits}
  {p d s t n e : ℕ} {u v a b c z : ℤ} {xs ys : List (Tag (period bits))}

def origin (bits p : ℕ) := 108*bits*p

def lane (v : ℤ) : Lanes := fun _ z => z = v

theorem tick_packet (pos : 0 < bits) (p d s : ℕ) :
    tick bits pos (2*(origin bits p+s)+d) = clock bits pos d s := by
  have e : 2*(origin bits p+s)+d = (2*s+d)+period bits*p := by
    unfold origin period
    rw [Nat.mul_assoc 108,Nat.mul_assoc 216]
    omega
  simp [e,tick,clock,Nat.add_mul_mod_self_left]

theorem run_tick (pos : 0 < bits) (u v : ℤ) (p d s : ℕ) :
    Run pos u d (origin bits p+s) (origin bits p+s+1) v v [clock bits pos d s] (lane v) := by
  let t := origin bits p+s
  let i := 2*(t:ℤ)+d
  have fit := fits_tick pos (2*(origin bits p+s)+d) u v
  rw [tick_packet] at fit
  push_cast at fit
  refine ⟨{Name u d t v},?_,?_⟩
  · intro key
    rw [Finset.mem_singleton]
    constructor
    · exact fun h => ⟨t,v,le_rfl,by unfold t; omega,rfl,h⟩
    rintro ⟨j,z,lo,hi,e,rfl⟩
    rw [show j = t by unfold t; omega,show z = v from e]
  · rw [strand_cons,strand_nil,List.append_nil,leave,
      show 2*((origin bits p+s+1 : ℕ) : ℤ)+d-2 = i by unfold i t; omega]
    exact Grid.Traced.one fit

theorem run_forward (pos : 0 < bits) (u v : ℤ) (p d s : ℕ) {n : ℕ} (hn : 0 < n) :
    Run pos u d (origin bits p+s) (origin bits p+s+n) v v (forward pos d s n) (lane v) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : n = 0
    · subst n
      simpa [forward] using run_tick pos u v p d s
    rw [forward,List.range'_1_concat,List.map_append,List.map_singleton]
    have a := ih (by omega)
    have b := run_tick pos u v p d (s+n)
    rw [← Nat.add_assoc] at b
    exact (a.append b).change (by intro j _ _ z; simp [merge])

theorem run_single (pos : 0 < bits) (u v : ℤ) (p : ℕ) (lt : s < e) :
    Run pos u 0 (origin bits p+s) (origin bits p+e) v v (single pos s e) (lane v) := by
  have h := run_forward pos u v p 0 s (by omega : 0 < e-s)
  rw [show origin bits p+s+(e-s) = origin bits p+e by omega] at h
  exact h

end FccHP.Stack
