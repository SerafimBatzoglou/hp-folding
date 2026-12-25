module

public import CubicHP.Optimizer

/-! The last two-reserve double is an actual alternative of the
optimizer. Convert the split of the retained times to the cumulative
counts tested by the local menu. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan
open Suffix
noncomputable section

variable {p : ℕ → Prop} {i n j loan s c h : ℕ} {time : ℕ → ℕ}

theorem Small.witnesses (a : Small p i n loan) (t : ℕ → ℕ)
    (d : Double.Offer p i n loan s c h j) :
    c+(h+2) ≤ sites p i n + loan ∧
    (row p t i n loan).mass (c-1+(h+2)) + (h+4) ≤
      (row p t i n loan).mass (sites p i n + loan) := by
  obtain ⟨l,u⟩ := d.inside
  have := delta (p := p) l.le
  have := delta (p := p) u.le
  have := delta (p := p) a.piece.lt.le
  have := d.anchors
  have := d.reserve
  have := d.later
  have := a.before t l u.le (show c-1+(h+2) < sites p i j + loan by omega)
  rw [a.finish]
  omega

theorem Small.spare (a : Small p i n loan) (t : ℕ → ℕ) (ph : s < 4) (r : 3 ≤ c)
    (d : Double.Offer p i n loan s c h j)
    (v : 0 < Double.pay h 16 (sites p i n + loan - c)) :
    Double.pay h 16 (sites p i n + loan - c) ≤
      best (row p t i n loan) 0 s (sites p i n + loan) := by
  obtain ⟨u,b⟩ := a.witnesses t d
  have l := d.large
  have g := d.rank
  let q := sites p i n + loan - c
  let k := c-3
  let x := Action.branch .spare q h
  have z := a.tail t (by have := d.inside; omega)
  have e : k+2 = c-1 := by unfold k; omega
  have f : c-1+q = sites p i n + loan - 1 := by unfold q; omega
  have y : c-1+1+q = sites p i n + loan := by unfold q; omega
  have fits : x.Legal (row p t i n loan) k ((s+k)%4) := by
    simp only [x,Action.Legal,Kind.kept,Kind.gross,Kind.fits]
    change 0 < h ∧ h ≤ q ∧ 0 < (row p t i n loan).y (k+2+q) ∧ 3*q < 6*h-16 ∧
      ((s+k)%4+2)%4 = 2 ∧ h+2 ≤ q ∧
      (row p t i n loan).mass (k+2+(h+2)) + (h+4) ≤ (row p t i n loan).mass (k+2+1+q)
    rw [e,f,y]
    unfold Double.pay at v
    unfold q k
    exact ⟨by omega,by omega,z,by omega,by omega,by omega,b⟩
  have pay := terminal (n := sites p i n + loan) ph fits (by
    simp only [x,Action.width,Kind.kept,q,k]
    omega)
  simp only [x,Action.gain,Kind.gross,q] at pay
  unfold Double.pay
  omega

theorem Small.long_bound (a : Small p i n loan) (t : ℕ → ℕ) (ph : s < 4)
    (l : 191 ≤ sites p i n + loan) :
    3*targets p i n + 1 + 115 ≤
      10 * best (row p t i n loan) 0 s (sites p i n + loan) := by
  obtain ⟨r,d,b,v⟩ := Double.final_offer a.piece a.loan_le l s
  have := a.spare t ph r d v
  omega

theorem Small.long_local (a : Small p i n loan) (t : ℕ → ℕ) (ph : s < 4)
    (l : 191 ≤ sites p i n + loan) (price u : ℕ) :
    Mixed.Local (Mixed.credit u)
      ⟨targets p i n,price,best (row p t i n loan) 0 s (sites p i n + loan)⟩ := by
  apply Double.positive
  have := a.long_bound t ph l
  omega

end
end CubicHP.Ratio.LocalPlan
