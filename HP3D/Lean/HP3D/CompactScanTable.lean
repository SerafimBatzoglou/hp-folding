module

public import HP3D.CompactScanCredit

/-! Reduce the signed prices and all pattern comparisons to four remaining families of bounds. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

def simplexPlus (z : ℕ → ℝ) (b : ℝ) (i : ℕ) :=
  if i = 10 then 10*(z 61+z 347) else masses z b i

theorem extra {P : ArcId → ℝ} {l b : ℝ} (t : Middle.Input (col P) l b)
    (u : col P 4 ≤ 1/200) :
    simplexPlus (col P) b 10 ≤ 1/10 := by
  simp only [simplexPlus,ite_true]
  linarith only [t.first.uv,t.second.uv,u]

theorem extra_simplex {P : ArcId → ℝ} {l b : ℝ} (h : Flow P)
    (t : Middle.Input (col P) l b) (a : 0 < b) :
    (∀ i, 0 ≤ simplexPlus (col P) b i) ∧ ∑ i ∈ range 10, simplexPlus (col P) b i = 1 := by
  constructor
  · intro i
    unfold simplexPlus
    split
    · exact mul_nonneg (by norm_num) (add_nonneg (t.pos 61) (t.pos 347))
    exact masses_nn h t a i
  rw [← masses_one (col P) a]
  exact sum_congr rfl fun i hi => ite_eq_right (mem_range.mp hi).ne

structure Table (n : ℕ) where
  grid : Grid
  loss : Fin 66 → ℤ
  B : Prices
  C : Coupons
  dim : 10 ≤ n
  signed : estimates grid loss
  coupons : tests n B C loss

/-- Outstanding comparisons after the two numerical families have been discharged. -/
structure Residual {n : ℕ} (T : Table n) (p z : ℕ → ℝ) (base : ℝ)
    (D L H A : Kernel) : Prop where
  matrix : ∀ k < 21, ∀ l < 21,
    unitPrice 1000000000000 T.grid k l ≤ signedMatrix (sym H) k l
  linear : ∀ i < 10, ∀ r,
    contract 10 p (priceB T.B r i) ≤ contract 15 (vertex r) (L i)
  graph : ∀ i < n, ∀ j < n, i ≤ j → A i j ≤ D i j + contract 15 (dev z) (priceC T.C i j)
  cubic : 0 ≤ base + triangle n p A

theorem apply_table {n : ℕ} (T : Table n) {P : ArcId → ℝ} (f : Flow P)
    {l b : ℝ} (h : Middle.Input (col P) l b) (pos : 0 < b) (u : col P 4 ≤ 1/200)
    {base : ℝ} {D L H A : Kernel}
    (r : Residual T (simplexPlus (col P) b) (col P) base D L H A) :
    0 ≤ estimate n (simplexPlus (col P) b) (dev (col P)) base D L H := by
  obtain ⟨p,t⟩ := extra_simplex f h pos
  exact small_match f (A:=A) (b:=priceB T.B) (c:=priceC T.C)
    (s:=1000000000000) (G:=T.grid) (loss:=T.loss) (η:=1/200)
    ⟨T.dim,fun i _ => p i,t,u,by norm_num,T.signed,r.matrix,r.linear,r.graph,
      compare_prices T.coupons,r.cubic⟩

end Scan

end
end HP3D.Profile.Compact
