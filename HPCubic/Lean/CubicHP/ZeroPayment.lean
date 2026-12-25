module

public import CubicHP.Loan

/-! At zero payment the only possible long target is three
secondaries at the second original site. No extension is present
and its price is eight thirds, consuming the incoming credit. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan
noncomputable section
open Suffix Mixed

variable {r : Row} {s j n i loan k N : ℕ} {p : ℕ → Prop}

theorem tip (ph : s < 4) (a : 2 ≤ j) (b : j < n) (t : 3 ≤ r.y j) :
    1 ≤ best r 0 s n := by
  let x := Action.branch .tip 1 1
  have y : r.mass j + (1+2) ≤ r.mass (j+1) := by
    unfold Row.y at t
    omega
  have l : x.Legal r (j-2) ((s+(j-2))%4) := by
    change 0 < 1 ∧ 1 ≤ 1 ∧ 0 < r.y (j-2+1+1) ∧ 3*1 < 4*1 ∧
      ((_ = 2 ∨ 1 ≤ 4) ∧ r.mass (j-2+1+1) + (1+2) ≤ r.mass (j-2+1+1+1))
    rw [show j-2+1+1 = j by omega]
    exact ⟨by decide,le_rfl,by omega,by decide,Or.inr (by decide),y⟩
  have d := terminal (n := j+1) ph l (by simp only [x,Action.width,Kind.kept]; omega)
  have e := monotone r 0 ph (show j+1 ≤ n from b)
  simp only [x,Action.gain,Kind.gross] at d
  omega

theorem mark_at_zero (h : Small p i n loan) (t : ℕ → ℕ) (ph : s < 4)
    (z : best (row p t i n loan) 0 s (sites p i n + loan) = 0)
    (l : k < sites p i n) (m : 3 ≤ amount p i n k) :
    k = 1 ∧ loan = 0 ∧ amount p i n k = 3 ∧ slot p i n 0 k = i+1 ∧ i+1 < n := by
  have a : k + loan < 2 := by
    by_contra! g
    have e := tip (r := row p t i n loan) ph g (Nat.add_lt_add_right l loan)
      (by rwa [shifted_y h t l])
    omega
  have cap := h.capacity t (show k+1+loan ≤ sites p i n+loan by omega)
  rw [shifted h t (by omega)] at cap
  have eq : k = 1 ∧ loan = 0 ∧ amount p i n k = 3 ∧ total p i n 0 k = 0 := by
    unfold amount at *
    omega
  have g : Small p i n 0 := ⟨h.piece,h.size,by decide⟩
  have b : k < sites p i n + 0 := l
  have f := g.position t (Nat.zero_le k) b.le
  rw [g.mass t b.le,eq.2.2.2] at f
  have := (g.valid b).2.1
  omega

theorem zero_due (a : Balanced p N) (t : ℕ → ℕ) (l : n ≤ N) (pos : 0 < n)
    (b : Double.size p n < 228)
    (z : (decidePiece p t (price p) n (incoming p t n)).payment = 0) :
    3 * targets p (prev p n) n ≤ price p n + credit (incoming p t n) := by
  have piece := a.piece pos l
  have h := shape piece b (incoming p t n)
  rw [payment piece b] at z
  apply charges h
  intro j hj
  by_cases m : 3 ≤ amount p (prev p n) n j
  · obtain ⟨w,e,q,x,y⟩ := mark_at_zero h t (phase _ _).isLt z hj m
    have g : ¬ singleton p (prev p n + 1) := fun d => by
      have := external a l (singleton_prev d piece.starts) y t
      omega
    have bonus_ok : bonus p (prev p n) n j := by
      unfold bonus
      rw [x]
      exact ⟨m,by omega,by simpa using piece.starts,g⟩
    rw [priceAt,ite_eq_left bonus_ok,ite_eq_left w,q]
    rw [reserve,ite_eq_left y] at e
    rw [credit,ite_eq_left e]
    decide
  have := base_price p (prev p n) n j
  omega

end
end CubicHP.Ratio.LocalPlan
