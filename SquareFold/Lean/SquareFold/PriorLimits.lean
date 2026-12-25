module

public import SquareFold.PriorGains

/-! The requested local prize is always covered by the opening
table. A singleton receiving a positive prize must be late. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

theorem prize_limit (S T : Finset ℤ) (U : ReadingZ) (x y : Window) :
    prize S T U x y ≤ 2 - oneY U y.1 := by
  have b := binary U y.1
  have t := binary U y.2
  have q := double_bounds U y.1
  unfold prize early weight
  split_ifs <;> omega

theorem award_limit (S T : Finset ℤ) (R U : ReadingZ) (x y : ℤ) :
    award S T R U x y ≤ if U.single y then 1 else 2 := by
  unfold award
  cases byKey keyX x (windows R) with
  | none => change (0:ℤ) ≤ _; split <;> decide
  | some a =>
    cases k : byKey keyY y (windows U) with
    | none => change (0:ℤ) ≤ _; split <;> decide
    | some b =>
      have e : b.1.slot.partner = some y := of_decide_eq_true (List.find?_some
        (p := fun v => decide (keyY v = some y)) k)
      apply (prize_limit S T U a b).trans
      simp only [oneY,Reading.tag,stamp,e,Option.map_some,zeroOpt,Option.getD_some,isOne]
      split <;> decide

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}

theorem rule_limit {m : Offer}
    (e : if m.insertion then m.singleton = true else m.singleton = single (X m.centerLeft B) m.tip) :
    rule d h m ≤ if m.singleton then 1 else 2 := by
  unfold rule lookupRule
  split
  · split <;> decide
  split at e
  · contradiction
  rw [e]
  cases q : m.centerLeft
  · exact award_limit _ _ _ _ _ _
  exact award_limit _ _ _ _ _ _

end SquareFold.Prior
