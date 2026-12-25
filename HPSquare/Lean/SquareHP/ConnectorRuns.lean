module

public import SquareHP.ConnectorEnds

/-! Exact run lengths in the orientation of the printed schedule. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open Draw
variable {s : Size} (B : s.Program) {t : ℕ}

theorem trail_run (y : ℤ) :
    Run (s.westX-B.tail,y) (s.westX,y) (B.tail+1) (trail s.westX B.tail y) := by
  have f := Run.eastward y (show s.westX-B.tail ≤ s.westX by omega)
  rw [show (s.westX-(s.westX-B.tail)).toNat = B.tail by omega] at f
  exact f

theorem arch_length (h : t < 20) (ne : t ≠ 10) :
    (B.eastX-s.westX + 6*((B.R:ℤ)+20-lowerRow t) + 40-2*(lowerRow t:ℤ)-2).toNat =
      B.outside t := by
  have := (pair h ne).1
  rw [outside,ite_eq_right ne]
  dsimp only [eastX,westX]
  omega

theorem outside_run (h : t < 20) :
    Run (B.armOut t) (B.armIn (t+1)) (B.outside t+1) (B.connector (t+1)) := by
  by_cases ne : t = 10
  · subst t
    have f := turn_run B.eastX B.outer_large
    rw [show (2*(B.R:ℤ)+1).toNat = 2*B.R+1 by omega] at f
    exact f
  have u := (pair h ne).1
  have r := arch_run B.outer_span B.outer_large (show (lowerRow t:ℤ) ≤ 18 by omega)
  rw [B.arch_length h ne] at r
  rw [B.regular_path h ne]
  rcases B.regular_ends h ne with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · exact r
  exact r.reverse

theorem initial_run :
    Run B.firstEnd (B.nextEnd 0) (B.schedule.lead+1) (B.connector 0) :=
  B.trail_run 0

theorem connector_run (h : t < 21) :
    Run (B.armOut t) (B.nextEnd (t+1)) (B.schedule.join t+1) (B.connector (t+1)) := by
  by_cases a : t < 20
  · rw [nextEnd,ite_eq_right (by omega),
      show B.schedule.join t = B.outside t from ite_eq_left a]
    exact B.outside_run a
  have : t = 20 := by omega
  subst t
  exact (B.trail_run 1).reverse

end SquareHP.Rails.Size.Program
