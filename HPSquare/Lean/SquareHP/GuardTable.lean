module

public import SquareHP.LevelRanks

/-! Extend the same position table on both sides of the middle.
    The right guard is measured backwards from each row's own end. -/
@[expose] public section
namespace SquareHP.Rails.Size
open Draw
variable {s : Size} {i k : ℕ}

def westX (s : Size) : ℤ := -↑s.guardSpan

theorem guard_positive (s : Size) : 0 < s.guardSpan := by
  have := s.lower
  unfold guardSpan guards anchor
  omega

theorem span_eq (s : Size) : (s.guardSpan:ℤ) = 118*(s.baseLink:ℤ) := by
  unfold guardSpan baseLink
  omega

namespace Program
variable (B : s.Program) (v : Positions)

def eastX : ℤ := ↑B.S + s.guardSpan

def extendTable (i k : ℕ) : Site :=
  if k < s.baseLink then (s.westX + 118*k,↑i)
  else if s.rightLink i < k then (B.eastX - 118*↑(s.width i-1-k),↑i)
  else v i k

theorem keep_middle (l : s.baseLink ≤ k) (u : k ≤ s.rightLink i) :
    B.extendTable v i k = v i k := by
  rw [extendTable,ite_eq_right (not_lt_of_ge l),ite_eq_right (not_lt_of_ge u)]

namespace Section
variable {B v} {R : Regions} (d : B.Section i (v i) (R i))
include d

theorem west_guard (a : k ≤ s.baseLink) :
    B.extendTable v i k = (s.westX+118*k,↑i) := by
  rcases a.eq_or_lt with rfl|l
  · rw [B.keep_middle v le_rfl (s.guard_ranks i).2.1.le,d.start]
    have := s.span_eq
    unfold westX
    exact Prod.ext (by dsimp; omega) rfl
  exact ite_eq_left l

theorem east_guard (l : s.rightLink i ≤ k) :
    B.extendTable v i k = (B.eastX-118*↑(s.width i-1-k),↑i) := by
  obtain ⟨_,a,_,b⟩ := s.guard_ranks i
  rcases l.eq_or_lt with rfl|u
  · rw [B.keep_middle v a.le le_rfl,d.finish,b]
    have := s.span_eq
    unfold eastX
    exact Prod.ext (by dsimp; omega) rfl
  rw [extendTable,ite_eq_right (by omega),ite_eq_left u]

theorem from_east (a : k < s.guards/2) :
    B.extendTable v i (s.width i-1-k) = (B.eastX-118*k,↑i) := by
  have := s.guard_ranks i
  rw [d.east_guard (by omega),show s.width i-1-(s.width i-1-k) = k by omega]

theorem full_ends :
    B.extendTable v i 0 = (s.westX,↑i) ∧
    B.extendTable v i (s.width i-1) = (B.eastX,↑i) := by
  rw [d.west_guard (Nat.zero_le _),d.east_guard (s.guard_ranks i).2.2.1]
  simp

end Section
end Program
end SquareHP.Rails.Size
