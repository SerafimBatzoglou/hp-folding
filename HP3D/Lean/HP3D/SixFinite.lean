module

public import HP3D.SixScore

/-! A finite six-level bound on the actual optimizer. The sum of the two face incomes is achieved up to a constant times the single error expression. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts Pads
noncomputable section
namespace Sweep

variable {t : Sample} {B L P W w s : ℕ} {f : Bool} {b : Gaps} {F : FaceRows (Fin t.n) t}
variable {a : Gaps} {G : FaceRows (Fin t.n) t} {k j r m u v : ℕ} {δ : ℝ}

theorem assembled {x y : Fin t.n → Fin s} {d c : Fin t.n → ℕ}
    (h : Setup F false B L P W w s b) (g : Setup G true B L P W w s a)
    (z : 40 ≤ t.n) (l : t.len=2*(t.n*B)) (e : t.block = a.reverse++[k]++b++[j])
    (p : Half t.n false b (turns F) ((Prism.place w false).carry (F.pool x)) (Prism.amount F d))
    (q : Half t.n true a (turns G) ((Prism.place w true).carry (G.pool y)) (Prism.amount G c)) :
    volume (Prism.pairBase w F G x y) + 2*(Prism.amount F d+Prism.amount G c) ≤
      2*value t.n t.block + 2*(Prism.chains F+Prism.chains G+8*(t.n*P)) := by
  obtain ⟨S,X,Y,D,M,C,T⟩ := meet q p k
  have u := budget_fit h g z l
  rw [e] at u
  have i := bridge_score M C u
  rw [← e] at i
  have := deduction h g l e
  unfold Prism.pairBase
  omega

def constant (u v r m : ℕ) := 2*factor u v r m+200

theorem combined (h : Setup F false B L P W w s b) (g : Setup G true B L P W w s a)
    (z : 40 ≤ t.n) (l : t.len=2*(t.n*B)) (e : t.block = a.reverse++[k]++b++[j])
    (p : Realized F b false u v r m s W w δ) (q : Realized G a true u v r m s W w δ)
    (d : 0 ≤ δ) :
    Prism.payments F (Bid.six u v r m).money + Prism.payments G (Bid.six u v r m).money ≤
      value t.n t.block + constant u v r m * noise t.n P B δ := by
  obtain ⟨I,x,u',i,fit,c,p⟩ := p
  obtain ⟨J,y,v',j',git,c',q⟩ := q
  have t₁ := Prism.joint fit git c c'
  have t₂ := Nat.cast_le (α:=ℝ) |>.mpr (assembled h g z l e p q)
  push_cast at t₂
  have t₃ := h.error_bound i d u v r m
  have t₄ := g.error_bound j' d u v r m
  have t₅ := rim h g
  have t₆ : (8:ℝ)*t.n*P+132*B+39*t.n*P ≤ 200*noise t.n P B δ := by
    unfold noise
    linarith only [show 0 ≤ δ*t.n*B by positivity,show 0 ≤ (t.n:ℝ)*P by positivity,
      Nat.cast_nonneg (α:=ℝ) B]
  unfold Prism.goal at t₁
  unfold constant
  linarith only [t₁,t₂,t₃,t₄,t₅,t₆]

end Sweep
end

end Tiles

end HP3D.Profile.Runs
