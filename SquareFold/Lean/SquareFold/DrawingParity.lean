module

public import SquareFold.DrawingPending

/-! Derive parity from the actual grid steps rather than from the
individual branches of the move decoder. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung

def shade (p : Site) := p.1+p.2

theorem adj_shade {p q : Site} (a : Adj p q) : shade q%2=(shade p+1)%2 := by
  rw [Fan.adj_iff] at a
  unfold shade
  omega

variable {f g k : ℕ} {d e R : ℤ} {M : ℤ → Prop}

theorem Trail.parity (t : Trail d) : shade (t.path d)%2=(shade (t.path 0)+d)%2 := by
  have aux (n : ℕ) (h : (n:ℤ) ≤ d) : shade (t.path n)%2=(shade (t.path 0)+n)%2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := ih (by omega)
      rw [Int.natCast_succ,adj_shade (t.step _ (by omega) (by omega))]
      omega
  simpa only [Int.toNat_of_nonneg t.len] using aux d.toNat (by have := t.len; omega)

theorem Tile.parity (t : Tile f g d e) : d%2=e%2 := by
  have a := t.a.parity
  have b := t.b.parity
  have c := adj_shade (rung f)
  have z := adj_shade (offset_adj t.x t.y (rung g))
  rw [t.startA,t.endA] at a
  rw [t.startB,t.endB] at b
  omega

theorem Route.parity (h : Route f g d e R M k) : d%2=e%2 := by
  induction h with
  | one t => exact t.parity
  | join _ _ a b => omega

end SquareFold.Drawing
