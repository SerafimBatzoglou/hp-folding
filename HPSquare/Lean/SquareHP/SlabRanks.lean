module

public import SquareHP.ThroughBridge

/-! A common clock and guard indices for every physical row.
    One selection function maps a row to the base of its program. -/
@[expose] public section
namespace SquareHP.Rails.Size
open Draw
variable (s : Size) {l i r : ℕ}

def rightLink (i : ℕ) := s.width i-s.guards/2

def Single (i : ℕ) := i ≤ 3 ∨ i = 9 ∨ i = 15

def baseRow (i : ℕ) :=
  if i ≤ 8 then 4 else if i = 9 then 9 else if i ≤ 14 then 10 else if i = 15 then 15 else 16

theorem base_fit (u : 4 ≤ i) (v : i ≤ 20) :
    Board.Fits (baseRow i) (i-baseRow i) ∧ baseRow i+(i-baseRow i) = i := by
  unfold Board.Fits Program.Block baseRow
  split_ifs <;> omega

theorem base_eq (a : Board.Fits l r) : baseRow (l+r) = l ∧ l+r-baseRow (l+r) = r := by
  have w := base_fit a.range.1 a.range.2
  exact w.1.unique a w.2

theorem row_cases (v : i ≤ 20) :
    i ≤ 3 ∨ (i = 9 ∨ i = 15) ∨ ∃ l r, Program.Block l ∧ r ≤ 4 ∧ i = l+r := by
  by_cases a : i ≤ 3
  · exact .inl a
  rcases base_fit (by omega : 4 ≤ i) v with ⟨⟨h,k⟩|⟨h,k⟩,e⟩
  · exact .inr (.inr ⟨_,_,h,k,e.symm⟩)
  exact .inr (.inl (by omega))

theorem guard_ranks (i : ℕ) :
    s.baseLink+1 = s.guards/2 ∧ s.baseLink < s.rightLink i ∧
      s.rightLink i ≤ s.width i-1 ∧ s.width i-1-s.rightLink i = s.baseLink := by
  have a := (s.bounds i).1
  have : 2 ≤ s.guards := by have := s.lower; unfold guards anchor; omega
  unfold baseLink rightLink
  omega

theorem compact_row (h : Single i) : s.rightLink i = s.baseLink+1 := by
  have t : s.width i = s.guards := by unfold Single at h; unfold width; split_ifs <;> omega
  have a := (s.guard_ranks i).1
  rw [rightLink,t,a]
  unfold guards
  omega

namespace Program
variable {s} (B : s.Program)

def ticks (i k : ℕ) := ∑ x ∈ Finset.range k, B.intra i x

theorem tick_step (i k : ℕ) : B.ticks i (k+1) = B.ticks i k+B.intra i k :=
  Finset.sum_range_succ _ _

theorem tick_word (x : HPos B.schedule.tape.word) :
    B.armClock x = B.ticks (B.lineNo x) (B.loc x) := B.arm_clock x

structure Section (i : ℕ) (v : ℕ → Site) (T : Site → Prop) : Prop where
  trace : Reads (B.ticks i) v s.baseLink (s.rightLink i) T
  start : v s.baseLink = (0,↑i)
  finish : v (s.rightLink i) = (↑B.S,↑i)
  width : ∀ p, T p → 0 ≤ p.1 ∧ p.1 ≤ B.S

end Program
namespace Plan
variable (P : Plan)

theorem right_rank (h : Program.Block l) (a : r ≤ 4) :
    P.size.rightLink (l+r) = P.finish l+1 := by
  rw [rightLink,h.width P.size (l+r) (by omega) (by omega),P.finish_eq h]
  have := P.size.guard_ranks l
  unfold rightLink at this
  omega

theorem tick_lane (h : Program.Block l) (a : r ≤ 4) :
    P.program.ticks (l+r) = P.timer l r := by
  funext k
  rw [Program.ticks,P.read h a]
  rfl

end Plan
end SquareHP.Rails.Size
