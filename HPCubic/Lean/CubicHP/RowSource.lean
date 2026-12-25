module

public import CubicHP.RowCursor
public import CubicHP.RetainTime

/-! Obtain the physical letters, and hence the winning moves and price,
directly from the input HP word on both parities and in both directions. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Opt
open Cost Run Circle

theorem atom_small (w : Word) (a b : ℕ) : atom w a b ≤ 18 := by
  have e : ∀ d : Bool, ∀ t : Fin 6, cross d.toNat t.val ≤ 18 := by decide
  unfold atom
  split
  · split <;> decide
  exact e _ _

theorem flip_small (k : ℕ) (b : k ≤ 18) : flip k ≤ 18 := by
  have e : ∀ i : Fin 19, flip i.val ≤ 18 := by decide
  exact e ⟨k,Nat.lt_succ_of_le b⟩

theorem row_entry (w : Word) (i j : Bool) (q : ℕ) :
    entry (row w i j) q = if q < minority w - 1 then
      if j then flip (label w i (minority w - 1 - 1 - q)) else label w i q
    else 0 := by
  unfold entry
  split
  next b =>
    rw [List.getElem?_eq_getElem (show q < (row w i j).length by rw [Interval.length]; exact b)]
    cases j <;> simp [row,turn,interval,List.getElem_reverse,List.getElem_range']
  next b =>
    rw [List.getElem?_eq_none (show (row w i j).length ≤ q by
      rw [Interval.length]; omega)]
    rfl

theorem row_small (w : Word) (i j : Bool) (q : ℕ) : entry (row w i j) q ≤ 18 := by
  rw [row_entry]
  split
  · split
    · exact flip_small _ (atom_small _ _ _)
    · exact atom_small _ _ _
  · decide

variable {U : Type} {x : U → Bits} {s : U → Word} {n m : U → ℕ}

theorem index_time (a : Input x s) (i : Bool) (k : Num x n) :
    Num x (fun u => index (s u) i (n u)) := by
  apply Num.locate ((Num.lit _ 2).mul a.minorityCount) k (p := fun u => site (s u) i)
  intro V g y j src b
  exact (((a.via g src).stamp b).mod (Num.lit _ 2)).eq (Num.lit _ i.toNat)

theorem direct_time (a : Input x s) (b : Num x n) :
    Cost.Reads x (fun u => direct (s u) (n u)) :=
  (Num.eq (a.stamp b).succ (a.stamp b.succ)).boolean

theorem atom_time (a : Input x s) (b : Num x n) (c : Num x m) :
    Num x (fun u => atom (s u) (n u) (m u)) := by
  have empty := ((a.stamp c).eq (a.stamp b).succ.succ).cond (Num.lit _ 0) (Num.lit _ 10)
  have k : Cost.Reads x (fun u => Run.level (m u-n u-1)) :=
    Num.capped (((c.sub b).sub (Num.lit _ 1)).sub (Num.lit _ 1)) 2
  have bits := (direct_time a b).pair (k.pair (direct_time a (c.sub (Num.lit _ 1))))
  have crossed := bits.number fun z => cross z.1.toNat (Run.encode z.2.1 z.2.2).val
  exact (c.eq b.succ).cond empty crossed

theorem label_time (a : Input x s) (i : Bool) (k : Num x n) :
    Num x (fun u => label (s u) i (n u)) :=
  atom_time a (index_time a i k) (index_time a i k.succ)

theorem flipped_time (a : Input x s) (i : Bool) (k : Num x n) :
    Num x (fun u => flip (label (s u) i (n u))) := by
  apply (((label_time a i k).capped 18).number fun z => flip z.val).congr
  intro u
  have b : label (s u) i (n u) ≤ 18 := atom_small _ _ _
  simp [LocalPlan.cap, Nat.min_eq_right b]

theorem row_time (a : Input x s) (i j : Bool) : RowInput x (fun u => row (s u) i j) where
  len := (a.minorityCount.sub (Num.lit _ 1)).congr fun _ => (Interval.length _ _ _).symm
  read := by
    intro V g y k src b
    have d := a.via g src
    have m := d.minorityCount.sub (Num.lit _ 1)
    have left := flipped_time d i ((m.sub (Num.lit _ 1)).sub b)
    have right := label_time d i b
    have choose := (Test.const y (j = true)).cond left right
    exact ((b.lt m).cond choose (Num.lit _ 0)).congr fun _ => (row_entry _ _ _ _).symm
  small := fun _ q => row_small _ _ _ q

/-- The machine computes the exact row price and the actual plan
from the original word. No bound on word length or number of gaps. -/
theorem optimize_time (l h i j : Bool) :
    PlanInput letters (fun w => plan l h (row w i j)) ∧
    Num letters (fun w => value (plan l h (row w i j))) := by
  have a := row_time (s := id) (x := letters) (Writes.input letters) i j
  exact ⟨a.plan_time l h,(a.score_time l h).congr fun _ => (attains _ _ _).symm⟩

end CubicHP.Ratio.Frontier.Interval.Opt
