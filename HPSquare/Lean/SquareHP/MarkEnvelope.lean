module

public import SquareHP.AxialContact

/-! Dimensions of the full four-mark section placed in a flexible
    movement, including its first and last H but neither movement. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
open Draw
variable (P : Plan) {l j r : ℕ} {p : Site}

theorem mark_times (valid : j ≤ P.size.countF l) (r : ℕ) :
    P.timer l r (P.marksEnd l j) =
      P.timer l r (P.marksStart l j) + P.marks r j + 118*(19*P.size.pitch l-5) := by
  have u := P.marks_order l j
  have v : P.marksEnd l j = P.place l (10+33*j)+19*P.size.pitch l := by
    unfold marksEnd place slot
    rw [show 29+33*j = 10+33*j+19 by omega,Nat.add_mul]
    omega
  have n : P.startRank l j = P.marksEnd l j+1 := rfl
  have s : P.timer l r (P.startRank l j) = P.timer l r (P.place l (10+33*j)) +
      ∑ x ∈ Finset.Ico (P.place l (10+33*j)) (P.startRank l j), P.listStep l r x := by
    unfold marksStart at u
    exact (Finset.sum_range_add_sum_Ico _ (by omega)).symm
  have m₁ : P.listStep l r (P.place l (10+33*j)) = P.movement l j false :=
    (P.list_move l r valid).1
  have m₂ : P.listStep l r (P.marksEnd l j) = P.movement l j true :=
    (P.list_move l r valid).2
  rw [P.joint_full r l valid,n,P.timer_next,m₂] at s
  rw [marksStart,P.timer_next,m₁]
  omega

theorem marks_length (valid : j ≤ P.size.countF l) :
    P.axisX l (P.marksEnd l j) =
      P.axisX l (P.marksStart l j) + P.size.wNat + 118*(19*P.size.pitch l-5) := by
  have t : P.marks 2 j = P.size.wNat := P.size.code_total valid
  simpa only [t] using P.mark_times valid 2

def markBand (p : Site) := -251*(P.size.wNat:ℤ) ≤ 1000*p.2 ∧
  1000*p.2 ≤ 4000+251*(P.size.wNat:ℤ)

theorem mark_band (hr : r ≤ 4) (hit : P.used l (P.marksStart l j) (P.marksEnd l j) r p) :
    P.markBand p := by
  obtain ⟨i,u,v,w⟩ := hit
  change P.stencil l (P.size.kind l i) r (localize (P.timer l) i p) at w
  generalize eq : P.size.kind l i = t at w
  cases t with
  | active g s => exact (P.marks_outside l j u v eq).elim
  | code g s =>
    have m := P.size.kind_ok l i
    rw [eq] at m
    obtain ⟨hg,_,_⟩ := m
    have d := P.size.V_bounds hg s
    have y := (Draw.mark_bounds (h := P.rise) (r := r) (P.size.legal_V hg s).1 w).tall
    dsimp only [localize] at y
    unfold markBand Size.wNat
    omega
  | plain | link | move _ _ =>
    simp only [stencil] at w
    have y : band p := (flat_bounds hr w).2
    unfold band at y
    unfold markBand
    omega

end SquareHP.Rails.Size.Plan
