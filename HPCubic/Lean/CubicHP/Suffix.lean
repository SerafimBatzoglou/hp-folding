module

public import CubicHP.ReadingTime

/-! The (+5,-3) partition. The previous boundary is the last strictly
earlier prefix of weight at most the current weight. -/
@[expose] public section
namespace CubicHP.Ratio
noncomputable section
open scoped Classical

namespace Suffix

def weight (p : ℕ → Prop) (n : ℕ) : ℤ := 8 * (tally p n : ℤ) - 3 * n
def sites (p : ℕ → Prop) (i j : ℕ) : ℕ := tally p j - tally p i
def targets (p : ℕ → Prop) (i j : ℕ) : ℕ := j - i - sites p i j

def rating (p : ℕ → Prop) (n i : ℕ) := if weight p i ≤ weight p n then 1 else 0
def prev (p : ℕ → Prop) (n : ℕ) := Search.winner (rating p n) n

def Balanced (p : ℕ → Prop) (N : ℕ) := ∀ i ≤ N, i ≤ 2 * tally p i

structure Piece (p : ℕ → Prop) (i n : ℕ) : Prop where
  lt : i < n
  valid : weight p i ≤ weight p n
  last : ∀ j, i < j → j < n → weight p n < weight p j

variable {p : ℕ → Prop} {i j n N : ℕ}

theorem left (w : Word) : Balanced (Circle.primary w) (Circle.size w) :=
  fun _ => Circle.left_prefix

theorem right (w : Word) : Balanced (Circle.opposite w) (Circle.size w) :=
  fun _ => Circle.right_prefix

theorem delta (h : i ≤ n) :
    tally p i + sites p i n = tally p n ∧
    i + sites p i n + targets p i n = n ∧
    weight p n - weight p i = 5 * (sites p i n : ℤ) - 3 * targets p i n := by
  have a := tally.add p i (n-i)
  rw [Nat.add_sub_of_le h] at a
  have := tally.bound (fun t => p (i+t)) (n-i)
  unfold weight targets sites
  omega

theorem unit (p : ℕ → Prop) (j : ℕ) :
    weight p (j+1) = weight p j + if p j then 5 else -3 := by
  unfold weight
  rw [tally.step]
  split <;> omega

theorem prior (a : weight p i ≤ weight p n) (b : i < n) :
    i ≤ prev p n := by
  apply Search.last_win (rating p n) b
  unfold rating
  split_ifs <;> omega

theorem previous (pos : 0 < n) (valid : 0 ≤ weight p n) : Piece p (prev p n) n := by
  have z : weight p 0 = 0 := by simp [weight]
  have t := Search.wins (rating p n) pos
  unfold rating at t
  rw [z,ite_eq_left valid] at t
  refine ⟨Search.winner_lt _ _ pos,?_,?_⟩
  · change 1 ≤ if weight p (prev p n) ≤ weight p n then 1 else 0 at t
    split at t <;> omega
  · intro j a b
    exact lt_of_not_ge fun e => (prior e b).not_gt a

theorem Balanced.piece (a : Balanced p N) (pos : 0 < n) (l : n ≤ N) :
    Piece p (prev p n) n := by
  have := a n l
  apply previous pos
  unfold weight
  omega

theorem Piece.unique (a : Piece p i n) (b : Piece p j n) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((a.last j h b.lt).not_ge b.valid)
  · exact h
  · exact False.elim ((b.last i h a.lt).not_ge a.valid)

theorem Piece.starts (a : Piece p i n) : p i := by
  have e := unit p i
  have := a.valid
  rcases Nat.eq_or_lt_of_le (show i+1 ≤ n from a.lt) with l|l
  · rw [l] at e
    split at e <;> first | assumption | omega
  · have := a.last (i+1) (Nat.lt_succ_self i) l
    split at e <;> first | assumption | omega

theorem Piece.singleton (a : Piece p i (j+1)) : i = j ↔ p j := by
  constructor
  · rintro rfl
    exact a.starts
  · intro h
    have e := unit p j
    rw [ite_eq_left h] at e
    have := a.lt
    by_contra! l
    have := a.last j (by omega) (by omega)
    omega

theorem Piece.counts (a : Piece p i n) :
    0 < sites p i n ∧ 3 * targets p i n ≤ 5 * sites p i n ∧
      5 * sites p i n ≤ 3 * targets p i n + 5 := by
  obtain ⟨x,y,z⟩ := delta (p := p) a.lt.le
  have t := a.valid
  have e := unit p i
  rw [ite_eq_left a.starts] at e
  rcases Nat.eq_or_lt_of_le (show i+1 ≤ n from a.lt) with l|l
  · rw [l] at e
    omega
  · have := a.last (i+1) (Nat.lt_succ_self i) l
    omega

theorem Piece.chunk (a : Piece p i n) (h : i+1 < n) :
    0 < targets p i n ∧ 5 * sites p i n < 3 * targets p i n + 5 := by
  have := a.last (i+1) (Nat.lt_succ_self i) h
  have := delta (p := p) a.lt.le
  have e := unit p i
  rw [ite_eq_left a.starts] at e
  have := a.counts
  omega

theorem Piece.prefix_bound (a : Piece p i n) (l : i ≤ j) (r : j ≤ n) :
    3 * targets p i j ≤ 5 * sites p i j := by
  have t := delta (p := p) l
  have := a.valid
  rcases l.eq_or_lt with e|e
  · subst j; omega
  rcases r.eq_or_lt with f|f
  · subst j; omega
  have := a.last j e f
  omega

theorem Piece.tail (a : Piece p i n) (l : i < j) (r : j < n) :
    5 * (n-j) < 8 * targets p j n := by
  have := a.last j l r
  have := delta (p := p) r.le
  omega

end Suffix

namespace Cost
open CubicHP.Machine.Stack Suffix

variable {U : Type} {x : U → Bits} {p : U → ℕ → Prop} {n : U → ℕ}

theorem Query.weight (a : Query x p) (i : Num x n) :
    Signed x (fun u => Suffix.weight (p u) (n u)) :=
  ⟨_,_,(Num.lit _ 8).mul (i.tallyOf a),(Num.lit _ 3).mul i,fun _ => by simp [Suffix.weight]⟩

theorem Query.prev (a : Query x p) (i : Num x n) :
    Num x (fun u => Suffix.prev (p u) (n u)) := by
  apply i.winner (f := fun u => rating (p u) (n u))
  intro V g y j src t
  have l := Query.weight (p := fun v => p (g v)) (a.via g src) t
  have r := (a.weight i).via g src
  exact (l.le r).cond (Num.lit _ 1) (Num.lit _ 0)

end Cost
end
end CubicHP.Ratio
