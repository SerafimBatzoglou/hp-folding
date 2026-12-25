module

public import SquareFold.Transport
public import SquareFold.Join
public import SquareFold.Three

/-! A rotation pruning certificate. Minimize a binary integer over
all counterexamples. A partly fixed coloring is unnecessary if the
largest rotated completion is smaller than the smallest completion. -/
@[expose] public section
namespace SquareFold.Circle.Orbit
open Partial

variable {n m : ℕ} {g : Fin n → ℕ} {c : Fin n → Bool}

def firstBits (c : Fin n → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => firstBits c k + if h : k < n then (if c ⟨k,h⟩ then 2^k else 0) else 0

def key (c : Fin n → Bool) := firstBits c n

theorem mono {b : Fin n → Bool} (h : ∀ i, c i = true → b i = true) :
    key c ≤ key b := by
  unfold key
  suffices ∀ k, firstBits c k ≤ firstBits b k from this n
  intro k
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [firstBits,firstBits]
    apply Nat.add_le_add ih
    split
    · split
      · rw [ite_eq_left (h _ ‹_›)]
      exact Nat.zero_le _
    exact le_rfl

def Canonical (c : Fin n → Bool) := ∀ a, key c ≤ key (c ∘ rot a)

def Wins (m : ℕ) (g : Fin n → ℕ) :=
  ∃ p : Plan n, p.accepts g = true ∧ rungTarget m ≤ p.value g

theorem undo {a : Fin n} (w : Wins m (g ∘ rot a)) : Wins m g := by
  obtain ⟨p,h,t⟩ := w
  obtain ⟨ck,sc⟩ := relabel_rot g a p
  exact ⟨_,ck.trans h,t.trans sc.ge⟩

theorem minimal (all : ∀ (c : Fin n → Bool) (g : Fin n → ℕ),
    valid m 0 c g → Canonical c → Wins m g)
    (v : valid m 0 c g) : Wins m g := by
  suffices ∀ t, ∀ (b : Fin n → Bool) (h : Fin n → ℕ), valid m 0 b h →
      key b = t → Wins m h from this _ c g v rfl
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro b h good e
    by_cases a : Canonical b
    · exact all _ _ good a
    unfold Canonical at a
    push Not at a
    obtain ⟨i,lt⟩ := a
    exact undo (ih _ (lt.trans_eq e) _ _ (valid_rot good i) rfl)

def lowerBits (n : ℕ) (l : List ℕ) (i : Fin n) := decide (i.val ∈ l)

def upperBits (n k r : ℕ) (l : List ℕ) (i : Fin n) :=
  decide (i.val ∈ l ∨ (0 < r ∧ i.val < k))

def prunes (k r : ℕ) (l : List ℕ) (a : Fin n) :=
  decide (key (upperBits n k r l ∘ rot a) < key (lowerBits n l))

theorem prune {k r : ℕ} {l : List ℕ} {a : Fin n}
    (canon : Canonical c) (rem : (remaining c k).card = r)
    (acc : ∀ i : Fin n, i.val ∈ l ↔ k ≤ i.val ∧ c i = true)
    (h : prunes k r l a = true) : False := by
  have lo : key (lowerBits n l) ≤ key c :=
    mono (fun i e => ((acc i).mp (of_decide_eq_true e)).2)
  have hi : key (c ∘ rot a) ≤ key (upperBits n k r l ∘ rot a) := by
    apply mono
    intro i e
    apply decide_eq_true
    by_cases u : k ≤ (rot a i).val
    · exact Or.inl ((acc _).mpr ⟨u,e⟩)
    have lt := lt_of_not_ge u
    have mem : rot a i ∈ remaining c k := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,lt,e⟩
    exact Or.inr ⟨rem ▸ Finset.card_pos.mpr ⟨_,mem⟩,lt⟩
  exact (not_lt.mpr (lo.trans ((canon _).trans hi))) (of_decide_eq_true h)

end SquareFold.Circle.Orbit
