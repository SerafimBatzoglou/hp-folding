module

public import SquareHP.RowClearance

/-! All 21 rows, from first to last H inclusive. The placement
    table witnessing the score is the one read by these walks. -/
@[expose] public section
namespace SquareHP.Rails
open Draw

namespace Size.Program
variable {s : Size} (B : s.Program)

structure Rows (v : Positions) (T : Regions) : Prop where
  trace : ∀ i, i ≤ 20 → Reads (B.ticks i) (v i) 0 (s.width i-1) (T i)
  ends : ∀ i, i ≤ 20 → v i 0 = (s.westX,↑i) ∧ v i (s.width i-1) = (B.eastX,↑i)
  exclusive : ∀ i, i ≤ 20 → ∀ j, j ≤ 20 → ∀ p, T i p → T j p → i = j
  room : ∀ i, i ≤ 20 → ∀ p, T i p →
    s.westX ≤ p.1 ∧ p.1 ≤ B.eastX ∧ p.2 < B.R ∧
      (p.1 = s.westX ∨ p.1 = B.eastX → p.2 = ↑i)

theorem MiddleRows.extend {P : Plan} {v : Positions} {T : Regions} {E : Finset ℕ}
    (m : P.program.MiddleRows E v T) : ∃ U, P.program.Rows (P.program.extendTable v) U := by
  let U : Regions := fun i p => P.program.extendSites T i p ∧ p.2 < P.program.R
  refine ⟨U,?_,fun i h => (m.section_at i h).full_ends,
    fun _ a _ b _ u w => m.outer_exclusive a b u.1 w.1,?_⟩
  · intro i h
    have d := m.section_at i h
    apply (Plan.row_trace d h).below (P.program.ticks_zero i)
    rw [d.full_ends.1]
    have := P.program.row_clearance h
    dsimp only
    omega
  intro i h p u
  obtain ⟨a,b,c⟩ := (m.section_at i h).horizontal_bounds u.1
  exact ⟨a,b,u.2,c⟩

end Size.Program

theorem Instance.Assignment.full_rows {A : Instance} (P : A.Assignment) :
    ∃ v T, A.s.Columns P.sacrificed v ∧ A.plan.program.Rows v T := by
  obtain ⟨v,R,m⟩ := P.middle_rows
  obtain ⟨U,g⟩ := m.extend
  exact ⟨_,U,m.columns (fun _ h => P.within h),g⟩

end SquareHP.Rails
