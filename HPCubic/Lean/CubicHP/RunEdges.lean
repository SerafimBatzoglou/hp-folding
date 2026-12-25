module

public import CubicHP.SwitchRuns

/-! Full run pairs in the original retained order. The two outer
indices are real markers. On the even line the assigned span starts
one position after lo, and on the odd line it ends one before hi. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Run
noncomputable section
open Finset Circle

def bit (w : Word) (k : ℕ) := Retain.stamp w k % 2

def prior (w : Word) (k : ℕ) := (range k).filter fun t => bit w t = 1
def later (w : Word) (k : ℕ) :=
  (range (size w)).filter fun t => k+1 < t ∧ bit w t = 0

def lo (w : Word) (k : ℕ) :=
  if h : (prior w k).Nonempty then (prior w k).max' h else 0

def hi (w : Word) (k : ℕ) :=
  if h : (later w k).Nonempty then (later w k).min' h else size w

structure Shape (w : Word) (k : ℕ) : Prop where
  first : lo w k < k
  last : k+1 < hi w k
  bound : hi w k < size w
  before : bit w (lo w k) = 1
  after : bit w (hi w k) = 0
  even : ∀ t, lo w k < t → t ≤ k → bit w t = 0
  odd : ∀ t, k < t → t < hi w k → bit w t = 1

variable {w : Word} {i j k t : ℕ}

theorem shape (h : k ∈ interior w) : Shape w k := by
  obtain ⟨e,o,⟨i,x,a⟩,j,b,y,c⟩ := inner_sites h
  have p : (prior w k).Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr x,a⟩⟩
  have q : (later w k).Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr b,y,c⟩⟩
  have m : lo w k ∈ prior w k := by rw [lo,dite_eq_left p]; exact max'_mem _ _
  have n : hi w k ∈ later w k := by rw [hi,dite_eq_left q]; exact min'_mem _ _
  obtain ⟨u,f⟩ := mem_filter.mp m
  obtain ⟨v,l,g⟩ := mem_filter.mp n
  refine ⟨mem_range.mp u,l,mem_range.mp v,f,g,?_,?_⟩
  · intro t r s
    rcases s.eq_or_lt with rfl|s
    · exact e
    by_contra h
    have z : t ∈ prior w k := mem_filter.mpr ⟨mem_range.mpr s,by unfold bit at *; omega⟩
    exact r.not_ge (by rw [lo,dite_eq_left p]; exact le_max' _ _ z)
  intro t r s
  rcases Nat.eq_or_lt_of_le (show k+1 ≤ t from r) with rfl|r
  · exact o
  by_contra h
  have z : t ∈ later w k := mem_filter.mpr ⟨mem_range.mpr (s.trans (mem_range.mp v)),
    r,by unfold bit at *; omega⟩
  exact s.not_ge (by rw [hi,dite_eq_left q]; exact min'_le _ _ z)

theorem Shape.separate (a : Shape w i) (b : Shape w j) (l : i < j) :
    hi w i ≤ lo w j + 1 := by
  have u : hi w i ≤ j := by
    by_contra! h
    have := a.odd j l h
    rw [b.even j b.first le_rfl] at this
    contradiction
  have := a.last
  by_contra! h
  have o := a.odd (hi w i-1) (by omega) (by omega)
  rw [b.even _ (by omega) (by omega)] at o
  contradiction

structure Adjacent (w : Word) (i j : ℕ) : Prop where
  lt : i < j
  gap : ∀ k ∈ linear w, i < k → k < j → False

theorem touching (a : Shape w i) (b : Shape w j) (l : Adjacent w i j) :
    hi w i = lo w j + 1 := by
  have u := a.separate b l.lt
  have v := b.first
  have y := b.bound
  have z := b.last
  have x := a.last
  by_contra h
  have aux (k : ℕ) (s : hi w i ≤ k) (t : k ≤ lo w j) : bit w k = 0 := by
    induction k, s using Nat.le_induction with
    | base => exact a.after
    | succ k hk ih =>
      have e := ih (by omega)
      by_contra m
      have o : bit w (k+1) = 1 := by unfold bit at *; omega
      exact l.gap k (mem_filter.mpr ⟨mem_range.mpr (by omega),e,Or.inr o⟩) (by omega) (by omega)
  have := aux _ (by omega) le_rfl
  rw [b.before] at this
  contradiction

end
end CubicHP.Ratio.Frontier.Run
