module

public import SquareHP.RowRanks
public import Mathlib.Data.Nat.Find

/-! Combine the twenty-one separate row programs into one explicit HP word.
    All indices below start at zero. -/
@[expose] public section
namespace SquareHP.Rails.Size
variable (s : Size)

theorem width_pos (r : ℕ) : 0 < s.width r := by
  have h := (s.bounds r).1
  have l := s.lower
  unfold guards anchor at h
  omega

theorem strict_start : StrictMono s.start := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [s.start_succ]
  exact Nat.lt_add_of_pos_right (s.width_pos _)

def owner (i : ℕ) : ℕ :=
  Nat.find (show ∃ t, t = 20 ∨ i < s.start (t+1) from ⟨20,Or.inl rfl⟩)

theorem owner_eq {i t : ℕ} (ht : t < 21) (lo : s.start t ≤ i) (hi : i < s.start (t+1)) :
    s.owner i = t := by
  have ok : ∃ j, j = 20 ∨ i < s.start (j+1) := ⟨t,Or.inr hi⟩
  change Nat.find ok = t
  have u := Nat.find_min' ok (m := t) (Or.inr hi)
  have e := Nat.find_spec ok
  rcases e with last|inRange
  · omega
  · by_contra ne
    have m := s.start_mono (show Nat.find ok + 1 ≤ t by omega)
    omega

/-- intra r j is the distance between local ranks j and j+1 of physical row r.
    join t connects word arms t and t+1, except that join 20 counts the P tail. -/
structure Schedule (s : Size) where
  lead : ℕ
  intra : ℕ → ℕ → ℕ
  join : ℕ → ℕ
  positive : 0 < lead
  ordinary : ∀ r, r < 21 → ∀ j, j+1 < s.width r →
    4 ≤ intra r j ∧ intra r j % 2 = 0
  exterior : ∀ t, t < 21 → 3 ≤ join t
  orientation : ∀ t, t < 20 → (join t % 2 = 1 ↔ t = 10)

namespace Schedule
variable {s : Size} (P : s.Schedule)

def distance (i : ℕ) : ℕ :=
  let t := s.owner i
  if i+1 = s.start (t+1) then P.join t
  else P.intra (row t) (if t < 11 then i-s.start t else s.start (t+1)-(i+2))

theorem inside {i t : ℕ} (ht : t < 21) (lo : s.start t ≤ i) (hi : i+1 < s.start (t+1)) :
    P.distance i = P.intra (row t)
      (if t < 11 then i-s.start t else s.start (t+1)-(i+2)) := by
  simp only [distance,s.owner_eq ht lo (by omega : i < s.start (t+1)), ite_eq_right (ne_of_lt hi)]

theorem at_end {i t : ℕ} (ht : t < 21) (hi : i+1 = s.start (t+1)) :
    P.distance i = P.join t := by
  have inc := s.strict_start (show t < t+1 by omega)
  simp only [distance, s.owner_eq ht (by omega : s.start t ≤ i) (by omega), ite_eq_left hi]

theorem specs {i : ℕ} (hi : i < s.firstH+s.secondH) :
    3 ≤ P.distance i ∧ (i+1 < s.firstH+s.secondH →
      (P.distance i % 2 = 1 ↔ i+1 = s.firstH)) := by
  have h : i < s.start 21 := by rw [s.all_count]; exact hi
  obtain ⟨t,ht,lo,up⟩ := Mark.locate h
  by_cases last : i+1 = s.start (t+1)
  · rw [P.at_end ht last]
    refine ⟨P.exterior t ht,fun e => ?_⟩
    have small : t < 20 := by
      have a : s.start (t+1) < s.start 21 := by rw [s.all_count,← last]; exact e
      have := s.strict_start.lt_iff_lt.mp a
      omega
    rw [P.orientation t small, last, ← s.split_count, s.strict_start.injective.eq_iff]
    omega
  · have next : i+1 < s.start (t+1) := by omega
    rw [P.inside ht lo next]
    have j : (if t < 11 then i-s.start t else s.start (t+1)-(i+2))+1 < s.width (row t) := by
      rw [s.start_succ] at next ⊢
      split <;> omega
    obtain ⟨wide,even⟩ := P.ordinary _ (row_range ht).1 _ j
    refine ⟨by omega,fun _ => ?_⟩
    have diff : i+1 ≠ s.firstH := by
      rw [← s.split_count]
      by_cases h' : t < 11
      · exact ne_of_lt (next.trans_le (s.start_mono h'))
      · have := s.start_mono (le_of_not_gt h')
        omega
    omega

def tape : s.Tape where
  lead := P.lead
  gap := P.distance
  left := P.positive
  wide _ h := (P.specs h).1
  odd _ h := (P.specs (Nat.lt_of_succ_lt h)).2 h

def word := P.tape.word

theorem join_time {t : ℕ} (h : t < 21) :
    P.tape.tick (s.start (t+1)) =
      P.tape.tick (s.start (t+1)-1) + P.join t := by
  have pos := s.strict_start (show 0 < t+1 by omega)
  have atLast : s.start (t+1)-1+1 = s.start (t+1) := by omega
  have g : P.tape.gap (s.start (t+1)-1) = P.join t := P.at_end h atLast
  have e := P.tape.next (s.start (t+1)-1)
  rw [atLast,g] at e
  exact e

end Schedule
end SquareHP.Rails.Size
