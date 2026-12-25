module

public import CubicHP.ElasticProof

/-! The exceptional long exits are indexed by a single short gap.
Zero denotes the case of no short primary gap. At height two only,
index two fixes the first secondary spacing instead. -/
@[expose] public section
namespace CubicHP.Ratio.Elastic.Extra

def count (q : ℕ) := if q = 2 then 3 else q

def early (k i : ℕ) : Spec :=
  if k = 0 then (4,1) else if k = i+1 then (2,0) else (2,1)

def late (q k i : ℕ) : Spec :=
  if q = 2 ∧ i = 0 then
    if k = 2 then (2,0) else if k = 0 then (4,1) else (2,1)
  else (2,1)

def slots (q k : ℕ) : List Spec :=
  [(2,0)] ++ (List.range (q-1)).map (early k) ++ [(3,1)] ++
    (List.range (q+1)).map (late q k) ++ [(5,1)]

def Certified (q k : ℕ) (r : Route) :=
  ∃ E, check r (slots q k) E (2*q+1)

def Group (q : ℕ) (rs : List Route) := ∀ k < count q, Certified q k (rs[k]?.getD [])

def Atlas (ts : List (List Route)) :=
  ∀ q, 2 ≤ q → q ≤ 28 → Group q (ts[q]?.getD [])

theorem unroll {P : ℕ → Prop} (k : ℕ) (a : P k)
    (b : ∀ j < k, P j) : ∀ j < k+1, P j := by
  intro j l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|t
  · exact a
  exact b j t

theorem extend {P : ℕ → Prop} (q : ℕ) (a : P (q+1))
    (b : ∀ j, 2 ≤ j → j ≤ q → P j) : ∀ j, 2 ≤ j → j ≤ q+1 → P j := by
  intro j l u
  rcases u.eq_or_lt with rfl|t
  · exact a
  exact b j l (Nat.le_of_lt_succ t)

end CubicHP.Ratio.Elastic.Extra
