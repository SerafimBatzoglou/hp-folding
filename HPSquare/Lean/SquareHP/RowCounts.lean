module

public import SquareHP.Spacers

/-! The 21 arms of RAILS. Physical row numbers are counted from the bottom
    of the intended drawing. In arbitrary folds these are just word labels. -/

@[expose] public section
namespace SquareHP.Rails

structure Size where
  m : ℕ
  q : ℕ
  pos : 0 < q
  enough : q ≤ m

namespace Size
variable (s : Size)

def groups := 40*s.m - 15*s.q
def mobile := 3*(39+33*s.groups)
def anchor := 171*s.mobile
def guards := 1000*s.anchor
def largest := s.guards+s.anchor
def extra := 2*s.anchor+s.mobile

def firstH := 11*s.guards + 3*s.extra
def secondH := 10*s.guards + 2*s.extra
def ceiling := 2*s.secondH

theorem inventory : s.groups = 10*s.m + 5*(3*s.q) + 30*(s.m-s.q) := by
  have := s.enough
  unfold groups
  omega

theorem lengths : 2475*s.m ≤ s.mobile ∧ s.mobile ≤ 4077*s.m := by
  have := s.pos
  have := s.enough
  unfold mobile groups
  omega

theorem lower : 0 < s.mobile := by unfold mobile; omega

theorem positive : 0 < s.firstH ∧ 0 < s.secondH := by
  have := s.lower
  unfold firstH secondH guards extra anchor
  omega

theorem linear : s.ceiling ≤ 20000000000*s.m := by
  have := s.lengths
  unfold ceiling secondH extra guards anchor
  omega

/-- Initial arm index in word order. Indices 0 through 10 are the A block. -/
def row (t : ℕ) : ℕ := if t < 11 then 2*t else 41-2*t

theorem row_range {t : ℕ} (ht : t < 21) :
    row t < 21 ∧ (row t % 2 = 0 ↔ t < 11) := by unfold row; split <;> omega

theorem row_inj {t u : ℕ} (ht : t < 21) (hu : u < 21) (h : row t = row u) :
    t = u := by unfold row at h; split_ifs at h <;> omega

def width (r : ℕ) : ℕ :=
  s.guards + if (4 ≤ r ∧ r ≤ 8) ∨ (16 ≤ r ∧ r ≤ 20) then s.anchor
             else if 10 ≤ r ∧ r ≤ 14 then s.mobile else 0

theorem bounds (r : ℕ) : s.guards ≤ s.width r ∧ s.width r ≤ s.largest := by
  unfold largest width anchor
  split_ifs <;> omega

def start (t : ℕ) : ℕ := ∑ i ∈ Finset.range t, s.width (row i)

theorem start_succ (t : ℕ) : s.start (t+1) = s.start t + s.width (row t) := by
  rw [start, Finset.sum_range_succ]
  rfl

theorem start_mono : Monotone s.start := by
  apply monotone_nat_of_le_succ
  intro i
  rw [s.start_succ]
  omega

theorem start_zero : s.start 0 = 0 := by simp [start]

theorem split_count : s.start 11 = s.firstH := by
  simp [start, Finset.sum_range_succ, width, row, firstH, extra]
  omega

theorem all_count : s.start 21 = s.firstH+s.secondH := by
  simp [start, Finset.sum_range_succ, width, row, firstH, secondH, extra]
  omega

abbrev Tape := Spacers s.firstH s.secondH

variable (tape : s.Tape) (f : Fold tape.word)

theorem second_sites : (side tape.word (!tape.firstColor)).card = s.secondH :=
  tape.second_count s.positive.1

theorem score_le : f.score ≤ s.ceiling := by
  have h := f.score_cap tape.capped (!tape.firstColor)
  rw [s.second_sites] at h
  exact h

theorem deficit : f.gap (!tape.firstColor) = s.ceiling - f.score := by
  rw [Fold.gap, s.second_sites]
  rfl

theorem paths : Nat.card f.graph.ConnectedComponent =
    s.guards + s.extra + (s.ceiling - f.score) := by
  have h := f.component_count tape.split tape.capped tape.privateP
  rw [tape.total] at h
  have b := s.score_le tape f
  unfold ceiling firstH secondH at *
  omega

theorem trivial_loss (big : s.mobile ≤ 672*(s.ceiling-f.score)) :
    s.q ≤ 40000*(s.ceiling-f.score) + 200000000 := by
  have := s.lengths
  have := s.enough
  omega

end Size
end SquareHP.Rails
