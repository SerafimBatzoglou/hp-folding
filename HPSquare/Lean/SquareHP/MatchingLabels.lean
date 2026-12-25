module

public import SquareHP.MatchingInput
import Mathlib.Tactic.Linarith

/-! The complete WELLS stability bound at the chosen scale, with the
    actual balanced matching labels as the output. -/
@[expose] public section
namespace SquareHP.Rails.Instance
variable (A : Instance) {i j : ℕ} {e : ℤ}

theorem tick_pos : 0 < A.s.tauZ := by
  have := A.s.eta_pos
  unfold Size.tauZ Size.lambdaZ
  omega

theorem numeric (h : i ∈ A.stock.T) : Strip.Label A.s.unitZ (A.stock.code i) := by
  obtain ⟨l,r⟩ := A.token_iff.mp h
  let j := (((i-A.s.m : ℕ):ℤ)+1)
  have u : 0 < j := by unfold j; omega
  have w : j ≤ 3*((A.s.m:ℤ)+1) := by unfold j; have := A.s.enough; omega
  change Strip.Label A.s.unitZ (j*A.s.tauZ)
  refine ⟨mul_nonneg u.le A.tick_pos.le,?_,?_⟩
  · have z := A.s.eta_pos
    have b := mul_le_mul_of_nonneg_right w z.le
    have t := mul_pos u z
    unfold Size.tauZ Size.lambdaZ
    linarith only [A.s.factor_lower,b,t]
  rw [Size.tauZ,← mul_assoc,mul_comm j,mul_assoc]
  omega

theorem injective (h : i ∈ A.stock.T) (g : j ∈ A.stock.T)
    (eq : A.stock.code i = A.stock.code j) : i = j := by
  have := A.token_iff.mp h
  have := A.token_iff.mp g
  simp only [stock] at eq
  have := mul_right_cancel₀ A.tick_pos.ne' eq
  omega

theorem ordered (p : 0 ≤ e) (b : 10000*e ≤ A.s.etaZ) : A.stock.Ordered e := by
  refine ⟨A.s.units p b,?_,?_,fun _ m => A.numeric m,fun _ m _ g => A.injective m g,
    ?_,fun _ m => A.tokens m,fun _ m => A.different m⟩
  · apply Finset.disjoint_left.mpr
    intro i m u
    simp only [Finset.mem_union,A.token_iff,A.cover_iff] at m
    have := A.frame_iff.mp u
    omega
  · apply Finset.disjoint_left.mpr
    intro i m u
    have := A.token_iff.mp m
    have := A.cover_iff.mp u
    omega
  intro i _ j _
  have := A.s.eta_pos
  exact Strip.label_spacing (((i-A.s.m:ℕ):ℤ)+1) (((j-A.s.m:ℕ):ℤ)+1) A.s.lambdaZ
    (by unfold Size.lambdaZ; omega)

theorem fixed : A.stock.Ordered 0 := A.ordered le_rfl (by have := A.s.eta_pos; omega)

variable {D : Finset ℕ} {p : ℕ → ℕ → Site} {v : ℕ → Site}

theorem wells (pos : 0 ≤ e) (b : 10000*e ≤ A.s.etaZ)
    (G : Strip.Packing A.stock.I D A.stock.len A.stock.rad p v A.stock.Q A.s.unitZ e) :
    A.Feasible (A.stock.diagram p v D e).decode ∧
      A.s.q ≤ (A.stock.diagram p v D e).decode.card + 338 + 60*D.card := by
  obtain ⟨a,t,c⟩ := A.counts
  have trim : 2*e+2*A.stock.a*A.stock.F.card ≤ A.stock.Z := by
    rw [a]
    exact A.s.trim_bound b
  obtain ⟨m,k⟩ := (A.ordered pos b).recover G t c trim
  exact ⟨A.feasible m,k⟩

end SquareHP.Rails.Instance
