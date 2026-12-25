module

public import SquareFold.EntrySwitch

/-! Only two local price checks remain once lengths are known.
An ordinary singleton following a partner by one step must be
discounted. A doubly credited insertion must have that unit step. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units Match

def Discount (x y : Offer) :=
  x.centerLeft ≠ y.centerLeft → y.insertion = false → y.singleton →
    x.insertion = false → y.center = x.tip+1 → y.charge ≤ 2

def Paired (x y : Offer) := y.insertion → 1 < y.charge → y.center = x.tip+1

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {k : ℕ} {u : Bool} {x y : Offer}

theorem insert_limit {sa sb : ℤ → Bool} {a b : Tab}
    (g : emit sa sb u a b = some y) (r : y.insertion) : y.charge ≤ 2 := by
  cases a with
  | plain x p =>
    cases b with
    | plain z q =>
      cases p <;> cases q <;> simp only [emit,insertEnd,reduceCtorEq] at g
      split_ifs at g <;> cases g <;> simp
    | marked _ _ _ => cases g; contradiction
  | marked _ _ _ =>
    cases b with
    | plain _ _ => cases g; contradiction
    | marked _ _ _ =>
      rw [emit] at g
      split at g <;> cases g <;> contradiction

theorem entry_of_prices (s : Sides A B) (i : x ∈ plan d h u k) (j : y ∈ plan d h u k)
    (l : Discount x y) (r : Paired x y) : Entry (Sites.period w) x y := by
  have a := plan_origin s i
  have b := plan_origin s j
  have q := offers_start j
  by_cases e : x.centerLeft = y.centerLeft
  · exact same_rule s a b e q (consistent_tip s i j e)
  obtain ⟨px,lx,c⟩ := switch_center s i j e
  obtain ⟨py,ly,f⟩ := switch_partner s i j e
  simp only [Entry,e,↓reduceIte]
  refine ⟨px,py,lx,ly,?_⟩
  by_cases t : y.insertion
  · obtain ⟨_,_,g⟩ := List.mem_filterMap.mp j
    have z := insert_limit g t
    by_cases v : 1 < y.charge
    · have w1 := r t v
      have a1 : front x < y.center := by unfold front width; split <;> omega
      have a2 : entryX (Sites.period w) x y = 1 := by
        rw [(switched_entries _ e).1,drift,ite_eq_left a1,w1]
        omega
      unfold switchPrice
      split_ifs <;> omega
    unfold switchPrice
    split_ifs <;> omega
  have u := Bool.eq_false_iff.mpr t
  unfold startPrice at q
  unfold switchPrice
  split
  · rename_i m
    rw [ite_eq_left m] at q
    have := f u m
    split
    · rename_i v
      exact l e u m (c v).2 (c v).1
    split <;> omega
  split at q <;> omega

end SquareFold.Alignment
