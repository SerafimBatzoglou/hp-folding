module

public import SquareFold.CountBill
public import SquareFold.FlatPrice
public import SquareFold.BoxAccept

/-! Attach additional tests to the sparse scan. They have access to
the same two physical sets as the original price. -/
@[expose] public section
namespace SquareFold.Units
open Middle Large

def Refines (W : ℤ) (reject : ChargeTest) : Prop :=
  ∀ (s t : Finset ℤ) {xs ys : List ℕ} {q x y k B H M E F : ℤ},
    let p := matrix s t
    let l := p.A+p.n
    let r := p.B+p.m
    q = (marks s t).card → y = (pairs t).card → x = (pairs s).card →
    k = 2*(count t:ℤ)-t.card →
    Parts xs (retained W x y H q l) →
    Parts ys (balanced W (E+q+r-x) (F+q+l) x k M) →
    E ≤ (xs.sum:ℤ) → F ≤ (ys.sum:ℤ) →
    2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ B →
    p.credit + Bonus.supplement s t + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B →
    (ys.length:ℤ) ≤ xs.length+l+r →
    sparse W q x y k B H M l r E F = false →
    reject q x y k B H M l r E F = false

theorem sparse_refines (W : ℤ) : Refines W (sparse W) := by
  unfold Refines
  intros
  assumption

theorem count_refines (W : ℤ) : Refines W (counted W) := by
  intro s t xs ys q x y k B H M E F p l r eq num nx sing px py e f ordinary posted gap prior
  unfold counted
  dsimp only
  rw [prior]
  simp only [Bool.false_eq_true,↓reduceIte]
  split
  · rename_i big
    apply Bool.or_eq_false_iff.mpr
    constructor
    · apply Bool.and_eq_false_iff.mpr
      by_cases ok : flatReady q y k l r
      · exact Or.inr (px.count_accept py e f ordinary posted gap (Bonus.flat_price s t eq num nx sing ok))
      exact Or.inl (decide_eq_false ok)
    apply Bool.and_eq_false_iff.mpr
    by_cases dense : q+2 ≤ y
    · exact Or.inr (px.count_accept py e f ordinary posted gap (Bonus.split_price s t eq num nx sing big dense))
    exact Or.inl (decide_eq_false dense)
  rfl

end SquareFold.Units
