module

public import SquareHP.SlabRanks

/-! The six rows without a five-lane program have exactly one
    spacer between the two inner guard ranks. -/
@[expose] public section
namespace SquareHP.Rails.Size
open Draw
variable {s : Size} {i : ℕ} {p : Site}

theorem Plan.wall_limits (P : Plan) (h : i ≤ 3) (u : P.wallLanes i p) :
    (0 ≤ p.1 ∧ p.1 ≤ P.S) ∧ p.2 ≤ 3 := by
  have l := P.legal_S.1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  all_goals
    norm_num [wallLanes,wallShape,bank,Draw.lower,down,rim,inner,chamber,stem,rect] at u
    omega

namespace Program
variable (B : s.Program)

def singleTable (i k : ℕ) : Site := if k = s.baseLink then (0,↑i) else (↑B.S,↑i)

theorem single_row (a : Single i) {T : Site → Prop}
    (d : Run (0,↑i) (↑B.S,↑i) (B.intra i s.baseLink+1) T)
    (w : ∀ p, T p → 0 ≤ p.1 ∧ p.1 ≤ B.S) : B.Section i (B.singleTable i) T := by
  have l : B.singleTable i s.baseLink = (0,↑i) := ite_eq_left rfl
  have u : B.singleTable i (s.baseLink+1) = (↑B.S,↑i) := ite_eq_right (by omega)
  refine ⟨?_,l,by rw [s.compact_row a,u],w⟩
  rw [s.compact_row a]
  apply Reads.single _ (B.tick_step i s.baseLink)
  rw [l,u]
  exact d

end Program
end SquareHP.Rails.Size

namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance) {i : ℕ}

theorem wall_section (h : i ≤ 3) :
    A.plan.program.Section i (A.plan.program.singleTable i) (A.plan.wallLanes i) :=
  A.plan.program.single_row (.inl h) (A.plan.wall_run i h) (fun _ u => (A.plan.wall_limits h u).1)

theorem bridge_section (h : i = 9 ∨ i = 15) :
    A.plan.program.Section i (A.plan.program.singleTable i) (A.bridgePath i) := by
  obtain ⟨d,m⟩ := A.through_bridge h
  exact A.plan.program.single_row (.inr h) d (fun p u => ⟨(m p u).1,(m p u).2.1⟩)

end SquareHP.Rails.Instance
