module

public import CubicHP.TrackWitness

/-! Join pieces with an optional intervening segment. A zero-length
list of intermediate sites simply leaves the two ends adjacent. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def via (f : Line) (b : ℕ) (g : Line) (c : ℕ) (h : Line) :=
  Double.join f b (Double.join g (c-1) h)

variable {f g h : Line} {a b c d : ℕ} {x y z w r s : Site} {P Q R : Site → Prop}

theorem Arc.via (v : Arc f a b x y P) (u : Arc h c d z w R) (l : b < c)
    (m : b+1 < c → Arc g (b+1) (c-1) r s Q)
    (t : Adj y z) (i : Adj y r) (j : Adj s z)
    (pq : ∀ p, P p → Q p → False) (pr : ∀ p, P p → R p → False)
    (qr : ∀ p, Q p → R p → False) :
    Arc (Board.via f b g c h) a d x w (fun p => P p ∨ Q p ∨ R p) := by
  rcases (show b+1 ≤ c by omega).eq_or_lt with e|e
  · have eq : Board.via f b g c h = Double.join f b h := by
      funext k
      unfold Board.via Double.join
      split_ifs <;> first | rfl | omega
    rw [eq]
    exact (v.chain u e t pr).region (fun _ k => k.imp_right Or.inr)
  exact v.chain ((m e).chain u (by omega) j qr) rfl i
    (fun p v e => e.elim (pq p v) (pr p v))

theorem via_left {i : ℕ} (m : i ≤ b) : via f b g c h i = f i :=
  Double.join_left _ _ m

theorem via_right {i : ℕ} (l : b < c) (m : c ≤ i) : via f b g c h i = h i := by
  rw [via,Double.join_right _ _ (by omega),Double.join_right _ _ (by omega)]

end CubicHP.Ratio.Slide.Board
