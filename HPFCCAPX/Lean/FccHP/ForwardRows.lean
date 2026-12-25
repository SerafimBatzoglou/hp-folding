module

public import FccHP.LegalBlock

/-! Consecutive forward visits and the two allowed boundary turns
of an excursion over an integral number of units. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits}

def forward (pos : 0 < bits) (d s n : ℕ) :=
  (List.range' s n).map (clock bits pos d)

theorem forward_block (d s : ℕ) {n : ℕ} (hn : 0 < n) :
    (seven bits pos).Block (clock bits pos d s) (clock bits pos d (s+n-1))
      (forward pos d s n) := by
  constructor
  · apply (List.isChain_map _).mpr
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.getElem_range',Nat.one_mul]
    rw [← Nat.add_assoc]
    exact clock_join d _
  · cases n with
    | zero => omega
    | succ n => rfl
  · cases n with
    | zero => omega
    | succ n =>
      rw [forward,List.range'_1_concat,List.map_append,List.getLast?_append]
      simp

theorem clock_optional (s : ℕ) :
    ((seven bits pos).optional (clock bits pos 0 s) ↔ s%3 = 2) ∧
    ((seven bits pos).optional (clock bits pos 0 s).flip ↔ s%3 = 0) := by
  have six : 6 ∣ period bits := ⟨36*bits,by unfold period; omega⟩
  change (designated _ ↔ _) ∧ (designated _ ↔ _)
  simp only [designated,clock,tick,Tag.flip,Nat.mod_mod_of_dvd _ six]
  simp
  omega

end FccHP.Seven
