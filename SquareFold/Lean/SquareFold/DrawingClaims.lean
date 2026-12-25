module

public import SquareFold.DrawingBonus

/-! Convert local times on either arm into increasing times on the
whole interval. Reversing the second arm reverses the claim. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (onArms)

structure Local (d : ℤ) (A : ℤ → Prop) (path : ℤ → Site) (i j : ℤ) : Prop where
  low : 0 ≤ i
  high : j ≤ d
  sep : i+1 < j
  a : A i
  b : A j
  near : Adj (path i) (path j)

namespace Tile
variable {d e i j R : ℤ} {f g : ℕ} {M : ℤ → Prop} (t : Tile f g d e)

theorem left_place (R : ℤ) (u : i ≤ d) : t.place R i = t.a.path i := ite_eq_left u

theorem right_place (room : d+e < R) (u : j ≤ e) :
    t.place R (R-j) = t.b.path j := by
  rw [place,ite_eq_right (by omega),show R-(R-j)=j by omega]

theorem onA (room : d+e < R) (p : Local d M t.a.path i j) :
    t.Earn R M (i,j) := by
  have := t.b.len
  have := p.low
  have := p.high
  have := p.sep
  refine ⟨?_,?_,?_,?_,p.sep,?_,p.a,p.b,?_⟩
  all_goals simp only [onArms]
  all_goals try omega
  rw [left_place _ _ (by omega),left_place _ _ p.high]
  exact p.near

theorem onB (room : d+e < R) (p : Local e (fun k => M (R-k)) t.b.path i j) :
    t.Earn R M (R-j,R-i) := by
  have := t.a.len
  have := p.low
  have := p.high
  have := p.sep
  refine ⟨?_,?_,?_,?_,?_,?_,p.b,p.a,?_⟩
  all_goals simp only [onArms]
  all_goals try omega
  rw [right_place _ room p.high,right_place _ room (by omega)]
  exact adj_symm p.near

theorem across (room : d+e < R) (l : 0 ≤ i) (u : i ≤ d) (v : 0 ≤ j) (w : j ≤ e)
    (fresh : i > 0 ∨ j > 0) (extra : i < d ∨ j < e)
    (a : M i) (b : M (R-j)) (h : Adj (t.a.path i) (t.b.path j)) :
    t.Earn R M (i,R-j) := by
  refine ⟨?_,?_,?_,?_,?_,?_,a,b,?_⟩
  all_goals simp only [onArms]
  all_goals try omega
  rw [left_place _ _ u,right_place _ room w]
  exact h

end Tile
end SquareFold.Drawing
