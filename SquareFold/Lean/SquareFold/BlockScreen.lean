module

public import SquareFold.CurveAccept
public import SquareFold.RunMinimum

/-! A conditional numerical test. The whole-unit upper bound on the
Y runs is an explicit additional hypothesis, not a conclusion here. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def blockCap (W a L x k M : ℤ) :=
  if 3*x ≤ W ∧ 2*((W+k+3)/2) ≤ a then min M (2*(W-1)-L-x+3) else M

def blockFail (B H M Y E F C : ℤ) :=
  decide (12*B < C + 24*minimumPairs E F H Y) || curveFail B H M E F C

def blockReject (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  let Y := blockCap W (E+q+r-x) (F+q+l) x k M
  blockFail B H M Y E F (splitCost q x y k l r) ||
    (decide (2 ≤ r) && allBetween 0 (q/2) fun f =>
      blockFail B H M Y E F (curveCost q x y k l r f))

def blockTest (i : Fin 292) :=
  Scan.both (chargeTest (blockReject (entry i).2)) i

def WithBlock (W : ℤ) (reject : ChargeTest) : Prop :=
  ∀ {xs ys : List ℕ} {H M E F B q y l r G X k : ℤ},
    Parts xs H → Parts ys M → H ≤ M → 1 ≤ M →
    E ≤ (xs.sum:ℤ) → F ≤ (ys.sum:ℤ) →
    2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ B →
    G + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B →
    splitCost q X y k l r ≤ 8*G →
    (∃ f, 0 ≤ f ∧ 2*f ≤ q ∧ (2 ≤ r → curveCost q X y k l r f ≤ 8*G)) →
    Parts ys (blockCap W (E+q+r-X) (F+q+l) X k M) →
    reject q X y k B H M l r E F = false

theorem block_budget {xs ys : List ℕ} {H M E F B C G Y : ℤ}
    (x : Parts xs H) (t : Parts ys M) (ord : H ≤ M) (pos : 1 ≤ M)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (ordinary : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ B)
    (posted : G + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B)
    (cap : Parts ys Y) (charge : C ≤ 8*G) : blockFail B H M Y E F C = false := by
  have m := minimum_lower x cap e f
  have a := curve_budget x t ord pos e f ordinary posted charge
  have z : C + 24*minimumPairs E F H Y ≤ 12*B := by
    linarith only [m,ordinary,posted,charge]
  simp only [blockFail,a,Bool.or_false,decide_eq_false_iff_not,not_lt,z]

theorem block_sound (W : ℤ) : WithBlock W (blockReject W) := by
  intro xs ys H M E F B q y l r G X k x t ord pos e f ordinary posted charge counts cap
  obtain ⟨n,lo,hi,c⟩ := counts
  have g := block_budget x t ord pos e f ordinary posted cap charge
  simp only [blockReject,g,Bool.false_or,Bool.and_eq_false_iff]
  by_cases many : 2 ≤ r
  · right
    apply Bool.eq_false_iff.mpr
    intro h
    have := between h lo (by omega)
    exact Bool.noConfusion ((block_budget x t ord pos e f ordinary posted cap (c many)).symm.trans this)
  left
  exact decide_eq_false many

end SquareFold.Middle
