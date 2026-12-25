module

public import SquareFold.WideRows
public import SquareFold.SoloPrice

/-! The small mark branch uses only the ordinary bill. On the other
branch test each lower charge against the same pair of run lists. -/
@[expose] public section
namespace SquareFold.Middle
open Large

theorem mass_budget {xs ys : List ℕ} {h M c E F l r B C G : ℤ}
    (x : Parts xs h) (y : Parts ys M) (ord : h ≤ M) (pos : 1 ≤ M)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (ordinary : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ B)
    (posted : G + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B)
    (cap : Parts ys c) (gap : (ys.length:ℤ) ≤ xs.length+l+r) (charge : C ≤ 8*G) :
    massFail B h M c E F l r C = false := by
  rw [massFail,solo_equal,block_budget x y ord pos e f ordinary posted cap charge,
    Bool.false_or]
  exact x.wide_accept cap e f ordinary posted gap charge

theorem mass_accept {xs ys : List ℕ} {W H M E F B q y l r G X k : ℤ}
    (px : Parts xs (retained W X y H q l)) (py : Parts ys M) (ord : H ≤ M) (pos : 1 ≤ M)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (ordinary : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ B)
    (posted : G + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B)
    (cap : Parts ys (balanced W (E+q+r-X) (F+q+l) X k M))
    (gap : (ys.length:ℤ) ≤ xs.length+l+r)
    (split : 7 ≤ q → splitCost q X y k l r ≤ 8*G)
    (counts : 7 ≤ q → ∃ f, 0 ≤ f ∧ 2*f ≤ q ∧ (2 ≤ r → curveCost q X y k l r f ≤ 8*G))
    (extra : 7 ≤ q → q ≤ 2*X+l ∧ soloFloor q X l r ≤ 8*G) :
    massReject W q X y k B H M l r E F = false := by
  have o : retained W X y H q l ≤ M := (min_le_left _ _).trans ord
  unfold massReject
  dsimp only
  split
  · rename_i big
    obtain ⟨n,lo,hi,c⟩ := counts big
    have ok := mass_budget px py o pos e f ordinary posted cap gap (split big)
    have solo := mass_budget px py o pos e f ordinary posted cap gap (extra big).2
    have no := decide_eq_false (not_lt.mpr (extra big).1)
    simp only [ok,no,solo,Bool.false_or,Bool.and_eq_false_iff]
    by_cases many : 2 ≤ r
    · right
      apply Bool.eq_false_iff.mpr
      intro h
      have := between h lo (by omega)
      exact Bool.noConfusion ((mass_budget px py o pos e f ordinary posted cap gap (c many)).symm.trans this)
    left
    exact decide_eq_false many
  apply decide_eq_false
  have := minimum_lower px cap e f
  have := mul_nonneg (show (0:ℤ) ≤ 2*xs.length by omega) (show (0:ℤ) ≤ ys.length by omega)
  omega

end SquareFold.Middle
