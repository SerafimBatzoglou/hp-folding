module

public import FccHP.WordBounds

/-! The cyclic marker clock, including both idle and active phases. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
def tick (bits : ℕ) (pos : 0 < bits) (u : ℕ) : Tag (period bits) :=
  ⟨⟨u % period bits,Nat.mod_lt _ (by unfold period; omega)⟩,true⟩

variable {bits : ℕ} {pos : 0 < bits}

theorem tick_next (u : ℕ) : (tick bits pos u).next = tick bits pos (u+1) := by
  unfold tick
  simp only [Tag.next,ite_true]
  congr 1
  apply Fin.ext
  have sz : 0 < period bits := by unfold period; omega
  have := Nat.mod_lt u sz
  simp only [Tag.up]
  rw [← Nat.mod_add_mod u (period bits) 1]
  split
  · rw [Nat.mod_eq_of_lt (show u%period bits+1 < period bits by omega)]
  · change 0 = _
    rw [show u%period bits+1 = period bits by omega,Nat.mod_self]

def clock (bits : ℕ) (pos : 0 < bits) (offset s : ℕ) :=
  tick bits pos (2*s+offset)

theorem clock_even (s : ℕ) : clock bits pos 0 s = calendar bits pos s := rfl

theorem clock_step (d s : ℕ) :
    (clock bits pos d s).next.next = clock bits pos d (s+1) := by
  rw [clock,tick_next,tick_next,clock,show 2*s+d+1+1 = 2*(s+1)+d by omega]

theorem clock_wrap (d : ℕ) : clock bits pos d (108*bits) = clock bits pos d 0 := by
  unfold clock tick
  simp only [Nat.mul_zero,Nat.zero_add,show 2*(108*bits) = period bits by unfold period; omega,
    Nat.add_mod_left]

theorem clock_join (d s : ℕ) : Tag.Join (seven bits pos).optional
    (clock bits pos d s) (clock bits pos d (s+1)).flip :=
  .inl (by rw [Tag.target,clock_step])

end FccHP.Seven
