module

public import SquareFold.TightFlags
public import SquareFold.SurplusCap

/-! Use the post-insertion credit limit for each flag population.
A budget shared across the readings suffices. -/
@[expose] public section
namespace SquareFold.Middle
open Large

theorem tight_cap {i R : ℤ} (lim : i ≤ 2 ∨ 2*(i*(i-2)) ≤ R) : i ≤ flagCap R := by
  have t : (1:ℤ)^2 ≤ 1+max 0 (R/2) := by norm_num
  rcases lim with lo|hi
  · have := lower_root t
    unfold flagCap
    omega
  have sqr : (i-1)^2 ≤ 1+max 0 (R/2) := by
    linarith only [show i*(i-2) ≤ max 0 (R/2) by omega]
  have := lower_root sqr
  unfold flagCap
  omega

variable {m N L t W : ℤ} {s : Ledger m N L t}

theorem surplus_score {depth : ℕ}
    (ok : Filters.checked surplusTest depth m N L (2*W-1) = true)
    (mat : Both s) (e : Extra s)
    (flags : Tight N L (2*t+1) s.b s.a s.u s.G₁ s.G₂) : W ≤ t := by
  by_contra! low
  have pos := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2.1
  have r := mat.failure low pos
  have test := Filters.accepted ok s.cover s.order r.possible r.bound
  obtain ⟨lim,cap⟩ := extra_bound low pos e mat
  have inc := r.possible.right
  simp only [surplusTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
  rcases test with fail|⟨lt,all⟩
  · omega
  obtain ⟨i,z,lo,ord,small,expense_le⟩ := flags lt
  obtain ⟨x,y⟩ := both_credits low pos s
  have hi : i ≤ flagCap (12*surplusCap (j m N L (2*W-1) s.b s.a)-3*j m N L (2*W-1) s.b s.a) :=
    tight_cap (by omega)
  have pass := of_decide_eq_true (between all (lo.trans ord) hi)
  have bad := extremes lo ord pass.1 pass.2
  have := s.cover
  have := s.order
  have mono : v L (2*W-1) s.b s.a ≤ v L (2*t+1) s.b s.a := by
    unfold v
    linarith only [mul_le_mul_of_nonneg_right (show 2*t+1 ≤ 2*W-1 by omega)
      (show 0 ≤ s.a by omega)]
  omega

end SquareFold.Middle
