module

public import SquareHP.FrameEdges

/-! The frame bars supporting a token have exactly its two well
    radii. A cover spans the whole interior between the terminals. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Strip
variable {A : Instance} (P : A.Assignment) {i j : ℕ}

def berthL (i : ℕ) := A.edgeX (P.host i) (P.fromBar i)
def berthR (i : ℕ) := A.edgeX (P.host i) (P.toBar i)

theorem berth_bounds (m : i ∈ A.objects) :
    A.edgeX (P.host i) 0 + 60*A.s.unitZ ≤ P.berthL i ∧
    P.berthR i + 60*A.s.unitZ ≤ A.edgeX (P.host i) 10 := by
  have h := P.host_frame m
  have := P.bar_range i
  exact ⟨A.bar_gap h (by omega),A.bar_gap h (by omega)⟩

theorem earlier (m : i ∈ A.objects) (n : j ∈ A.objects) (lt : P.host i < P.host j) :
    P.berthR i + 60*A.s.unitZ ≤ P.berthL j := by
  have u := A.frame_gap lt (A.frame_iff.mp (P.host_frame n)).le
  have := P.berth_bounds m
  have := P.berth_bounds n
  have p : 0 < A.s.unitZ := A.fixed.scale.pos
  have q := A.s.eta_pos
  unfold Size.lambdaZ at u
  omega

theorem berth_gap (m : i ∈ A.objects) (n : j ∈ A.objects) (ne : i ≠ j) :
    P.berthR i + 60*A.s.unitZ ≤ P.berthL j ∨ P.berthR j + 60*A.s.unitZ ≤ P.berthL i := by
  rcases lt_trichotomy (P.host i) (P.host j) with h|h|h
  · exact .inl (P.earlier m n h)
  · rcases P.separated_slots m n ne h with u|u
    · left
      rw [berthR,h]
      exact A.bar_gap (P.host_frame n) u
    right
    rw [berthL,h]
    exact A.bar_gap (P.host_frame n) u
  exact .inr (P.earlier n m h)

theorem token_berth (m : i ∈ A.stock.T) :
    P.berthR i = P.berthL i + 120*A.s.unitZ + 4*A.stock.code (P.label i) := by
  have u : P.toBar i = P.fromBar i+2 := ite_eq_left m
  have a := P.well_bars m (P.fromBar i) le_rfl (by omega)
  have b := P.well_bars m (P.fromBar i+1) (by omega) (by omega)
  rw [berthR,berthL,u,edgeX,edgeX,extent_succ,extent_succ,a,b]
  omega

theorem cover_berth (m : i ∈ A.stock.C) :
    P.berthR i = P.berthL i + A.stock.width (P.host i) - 176*A.s.unitZ := by
  obtain ⟨a,b⟩ := A.bar_end (P.cover_host m).1
  have u := A.fixed.not_token m
  rw [berthR,berthL,toBar,fromBar,ite_eq_right u,ite_eq_right u,edgeX,edgeX,a,b]
  omega

end SquareHP.Rails.Instance.Assignment
