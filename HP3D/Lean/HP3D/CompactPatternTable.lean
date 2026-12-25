module

public import HP3D.CompactPatternSimplex

/-! Reduce every larger-match table to five families of tests in the shifted coordinates. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Pattern
open HP3D.Profile.Compact.Scan
/-- A single table on one subinterval. Its individual prices are
already expressed in the shifted coordinates. -/
structure Data where
  bonus : Offers
  fee : Fin 67 → Kernel
  gain : Kernel
  rebate : ℕ → Kernel
  capacity : ℕ → Kernel

def Data.pay (s : Data) (iso : Bool) (axis : ℕ) (lo : ℝ) :=
  invoice (routes iso) axis lo s.bonus s.fee

def Data.entries (s : Data) (iso : Bool) (q : ℕ → ℝ) : Offers :=
  fun r i => contract (10+routes iso) q (s.fee r i)

def adjusted (iso : Bool) (axis : ℕ) (lo : ℝ) (D L : Kernel) :=
  move (routes iso) axis lo (basis iso) L D

structure Verified (iso : Bool) (axis : ℕ) (lo : ℝ) (q z : ℕ → ℝ) (C : ℝ)
    (D L H : Kernel) (s : Data) : Prop where
  pairs : PairBound (routes iso) (mapping iso) H s.bonus
  linear : Individual (routes iso) (mapping iso) (basis iso) L (s.entries iso q)
  sign : ∀ i < 10+routes iso, ∀ j < 10+routes iso, i ≤ j → ∀ t < 7, 0 ≤ s.capacity i j t
  graph : ∀ i < 10+routes iso, ∀ j < 10+routes iso, i ≤ j →
    s.gain i j ≤ adjusted iso axis lo D L i j +
      contract 15 (dev z) (s.rebate i j) - contract 7 (supply z) (s.capacity i j)
  numeric : ∀ i < 10+routes iso, ∀ j < 10+routes iso, i ≤ j → ∀ r,
    contract 15 (pattern r) (s.rebate i j)-contract 7 (fun t => pattern r (15+t)) (s.capacity i j)
      ≤ s.pay iso axis lo r i j
  cubic : 0 ≤ C+triangle (10+routes iso) q s.gain

theorem close {P : ArcId → ℝ} {l b lo C : ℝ} {iso : Bool} {axis : ℕ}
    {D L H : Kernel} {s : Data} (f : Flow P) (t : Middle.Input (col P) l b)
    (p : 0 < b) (a : lo ≤ rates iso (col P) axis)
    (h : Verified iso axis lo (coords iso axis lo b (col P)) (col P) C D L H s) :
    0 ≤ estimate 10 (simplexPlus (col P) b) (dev (col P)) C D L H := by
  have c := records iso axis lo (col P) p
  apply lower f (n:=10+routes iso) (k:=routes iso) (q:=coords iso axis lo b (col P))
    (T:=mapping iso) (d:=basis iso) (D':=adjusted iso axis lo D L)
    (b:=s.bonus) (e:=s.entries iso (coords iso axis lo b (col P)))
    (K:=s.pay iso axis lo) (A:=s.gain) (c:=s.rebate) (γ:=s.capacity)
  exact ⟨fun i _ => (extra_simplex f t p).1 i,c.unit,
    fun j _ => positive f t p a j,h.pairs,h.linear,c.shifted _ _ _,c.paid _ _,
    h.sign,h.graph,h.numeric,h.cubic⟩

end Pattern
end
end HP3D.Profile.Compact
