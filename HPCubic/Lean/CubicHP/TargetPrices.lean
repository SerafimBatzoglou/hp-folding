module

public import CubicHP.SmallTime

/-! Original, unextended site runs. Prices use the preceding nonempty
target on the whole reading, even across a piece boundary. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan
noncomputable section
open Suffix
open scoped Classical

def singleton (p : ℕ → Prop) (r : ℕ) : Prop :=
  ∃ j < r, ¬p j ∧ (j = 0 ∨ p (j-1)) ∧ ∀ k, j < k → k < r → p k

def amount (p : ℕ → Prop) (i n k : ℕ) :=
  total p i n 0 (k+1) - total p i n 0 k

def bonus (p : ℕ → Prop) (i n k : ℕ) : Prop :=
  let j := slot p i n 0 k
  3 ≤ amount p i n k ∧ i < j ∧ p (j-1) ∧ ¬ singleton p j

def priceAt (p : ℕ → Prop) (i n k : ℕ) :=
  3*min 2 (amount p i n k) + if bonus p i n k then 2 else 0

def due (p : ℕ → Prop) (i n m : ℕ) :=
  ∑ k ∈ Finset.range m, priceAt p i n k

def price (p : ℕ → Prop) (n : ℕ) :=
  due p (prev p n) n (Double.size p n)

variable {p : ℕ → Prop} {i n loan k : ℕ}

theorem due_step (p : ℕ → Prop) (i n k : ℕ) :
    due p i n (k+1) = due p i n k + priceAt p i n k := Finset.sum_range_succ _ _

theorem base_price (p : ℕ → Prop) (i n k : ℕ) :
    3 * min 2 (amount p i n k) ≤ priceAt p i n k := Nat.le_add_right _ _

theorem singleton_prev (t : singleton p (i+1)) (a : p i) : singleton p i := by
  obtain ⟨j,h,m,r,g⟩ := t
  have : j ≠ i := fun e => m (e.symm ▸ a)
  exact ⟨j,by omega,m,r,fun k x y => g k x (by omega)⟩

theorem total_mono (a : Small p i n loan) (h : k < sites p i n) :
    total p i n 0 k ≤ total p i n 0 (k+1) := by
  have g : Small p i n 0 := ⟨a.piece,a.size,by decide⟩
  have r := g.gap id (Nat.zero_le k) (by omega)
  have t := g.position id (Nat.zero_le k) (by omega)
  have u := g.position id (Nat.zero_le (k+1)) (by omega)
  rw [← g.mass id (by omega : k ≤ sites p i n + 0),
    ← g.mass id (by omega : k+1 ≤ sites p i n + 0)]
  omega

theorem shifted (a : Small p i n loan) (t : ℕ → ℕ) (h : k ≤ sites p i n) :
    (row p t i n loan).mass (k+loan) = total p i n 0 k := by
  rw [a.mass t (by omega)]
  simp [total,slot]

theorem shifted_y (a : Small p i n loan) (t : ℕ → ℕ) (h : k < sites p i n) :
    (row p t i n loan).y (k+loan) = amount p i n k := by
  rw [Row.y,show k+loan+1 = k+1+loan by omega,shifted a t (by omega),shifted a t h.le,amount]

theorem total_end (a : Small p i n loan) :
    total p i n 0 (sites p i n) = targets p i n := by
  rw [← shifted a id le_rfl,a.finish]

theorem total_zero (a : Small p i n loan) : total p i n 0 0 = 0 := by
  rw [← shifted a id (Nat.zero_le _),a.start id (by omega)]

theorem charges {v : ℕ} (a : Small p i n loan)
    (pay : ∀ j < sites p i n, 3*amount p i n j ≤ priceAt p i n j +
      if j = 1 then v else 0) :
    3*targets p i n ≤ due p i n (sites p i n) + v := by
  have aux (m : ℕ) (h : m ≤ sites p i n) :
      3*total p i n 0 m ≤ due p i n m + if 1 < m then v else 0 := by
    induction m with
    | zero => rw [total_zero a]; omega
    | succ m ih =>
      have t := ih (by omega)
      have l := pay m h
      have := total_mono a h
      unfold amount at l
      rw [due_step]
      split_ifs at * <;> omega
  have e := aux _ le_rfl
  rw [total_end a] at e
  split at e <;> omega

theorem no_marks (a : Small p i n loan) (h : ∀ j < sites p i n, amount p i n j ≤ 2) :
    3*targets p i n ≤ due p i n (sites p i n) := by
  rw [← Nat.add_zero (due _ _ _ _)]
  apply charges a
  intro j b
  have := h j b
  have := base_price p i n j
  omega

end
end CubicHP.Ratio.LocalPlan
