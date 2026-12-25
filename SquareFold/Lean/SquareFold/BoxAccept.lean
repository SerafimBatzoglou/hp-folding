module

public import SquareFold.BoxBill
public import SquareFold.MassAccept

/-! The peeled-area test uses just the posted bill, even in rows
with too few free doubles for the two-product charge. -/
@[expose] public section
namespace SquareFold.Middle
open Large

theorem box_accept {xs ys : List ℕ} {h c E F l r B C G : ℤ}
    (x : Parts xs h) (y : Parts ys c)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (posted : G + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B)
    (gap : (ys.length:ℤ) ≤ xs.length+l+r) (charge : C ≤ 8*G) :
    boxFail B h c E F l r C = false := by
  have u := x.raising (le_max_left h c)
  have v := y.raising (le_max_right h c)
  have z := u.lower v
  have basic : (xs.length:ℤ)*ys.length ≤ runPairs xs ys := by
    rw [← Nat.cast_mul]
    omega
  simp only [boxFail,decide_eq_false_iff_not]
  rintro (bad|⟨hp,cp,big,many,bad⟩|⟨hp,cp,dp,big,many,ep,lr,coef,bad⟩)
  · have := runs_min xs ys
    omega
  · have p := x.many (big.trans_le e) hp
    have q := y.many (many.trans_le f) cp
    have a := Nat.mul_le_mul_left xs.length q
    have b := Nat.mul_le_mul_right ys.length p
    have := u.rest
    have := v.rest
    rw [← Nat.cast_mul] at posted
    omega
  have p := x.many (big.trans_le e) hp
  have q := y.three cp (many.trans_le f)
  have d0 : 0 ≤ max h c - 1 := by omega
  have ar := x.peeled_area y d0 (by omega) (by omega)
  have := y.rest
  have bb := bill_box (u := l+r+3) dp (by omega : (2:ℤ) ≤ xs.length)
    (by omega : (3:ℤ) ≤ ys.length) coef (by omega) (by omega) e f (by omega) basic ar
  unfold floorBox at bb
  linarith only [bad,bb,mul_le_mul_of_nonneg_right posted d0,mul_le_mul_of_nonneg_right charge d0]

theorem sparse_accept {xs ys : List ℕ} {W H M E F B q y l r G X k : ℤ}
    (px : Parts xs (retained W X y H q l)) (py : Parts ys M) (ord : H ≤ M) (pos : 1 ≤ M)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (ordinary : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ B)
    (posted : G + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B)
    (cap : Parts ys (balanced W (E+q+r-X) (F+q+l) X k M))
    (gap : (ys.length:ℤ) ≤ xs.length+l+r)
    (split : 7 ≤ q → q+2 ≤ y → splitCost q X y k l r ≤ 8*G)
    (counts : 7 ≤ q → q+2 ≤ y → ∃ f, 0 ≤ f ∧ 2*f ≤ q ∧ (2 ≤ r → curveCost q X y k l r f ≤ 8*G))
    (extra : 7 ≤ q → q ≤ 2*X+l ∧ soloFloor q X l r ≤ 8*G) :
    sparse W q X y k B H M l r E F = false := by
  have o : retained W X y H q l ≤ M := (min_le_left _ _).trans ord
  unfold sparse
  dsimp only
  split
  · rename_i big
    have pay (C : ℤ) (b : C ≤ 8*G) :
        (massFail B (retained W X y H q l) M (balanced W (E+q+r-X) (F+q+l) X k M) E F l r C ||
          boxFail B (retained W X y H q l) (balanced W (E+q+r-X) (F+q+l) X k M) E F l r C) = false := by
      rw [mass_budget px py o pos e f ordinary posted cap gap b,box_accept px cap e f posted gap b]
      rfl
    have no := decide_eq_false (not_lt.mpr (extra big).1)
    refine Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr
      ⟨Bool.or_eq_false_iff.mpr ⟨no,?_⟩,pay _ (extra big).2⟩,?_⟩
    · by_cases dense : q+2 ≤ y
      · exact Bool.and_eq_false_iff.mpr (Or.inr (pay _ (split big dense)))
      exact Bool.and_eq_false_iff.mpr (Or.inl (decide_eq_false dense))
    apply Bool.and_eq_false_iff.mpr
    by_cases many : q+2 ≤ y ∧ 2 ≤ r
    · right
      obtain ⟨n,lo,hi,c⟩ := counts big many.1
      apply Bool.eq_false_iff.mpr
      intro h
      have := between h lo (by omega)
      exact Bool.noConfusion ((pay _ (c many.2)).symm.trans this)
    left
    exact decide_eq_false many
  apply decide_eq_false
  have := minimum_lower px cap e f
  have := mul_nonneg (show (0:ℤ) ≤ 2*xs.length by omega) (show (0:ℤ) ≤ ys.length by omega)
  omega

end SquareFold.Middle
