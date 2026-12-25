module

public import SquareHP.Correction

/-! Resolve the activation and movement exceptions on all five lanes,
    with spacer indices read in rank order, including the reverse rows. -/
@[expose] public section
namespace SquareHP.Rails

theorem sum_pair {a b i j : ℕ} (f : ℕ → ℕ) (lo : a ≤ i) (lt : i < j) (hi : j < b)
    (flat : ∀ x, a ≤ x → x < b → x ≠ i → x ≠ j → f x = 118) :
    ∑ x ∈ Finset.Ico a b, f x = f i+f j+118*(b-a-2) := by
  have sub : ({i,j} : Finset ℕ) ⊆ Finset.Ico a b := by
    intro x h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have rest (x) (h : x ∈ Finset.Ico a b \ {i,j}) : f x = 118 := by
    simp only [Finset.mem_sdiff,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton] at h
    apply flat <;> omega
  have u : i ∉ ({j} : Finset ℕ) := by simpa using lt.ne
  rw [← Finset.sum_sdiff sub,Finset.sum_congr rfl rest,Finset.sum_const,smul_eq_mul,
    Finset.card_sdiff_of_subset sub,Nat.card_Ico,Finset.sum_insert u,Finset.sum_singleton,
    Finset.card_insert_of_notMem u,Finset.card_singleton]
  omega

namespace Size.Plan
variable (P : Plan) (r : ℕ) {l j x : ℕ}

theorem group_plain (hj : j < P.size.countF l) (lo : P.startRank l j ≤ x) (hi : x < P.endRank l j)
    (first : x ≠ P.place l (31+33*j)) (last : x ≠ P.place l (33+33*j)) :
    P.listStep l r x = 118 := by
  rw [listStep,Size.kind]
  split
  next eq =>
    let m := (x-P.size.baseLink)/P.size.pitch l
    have e : x = P.place l m := eq
    have left : 29+33*j < m := by
      by_contra! h
      exact Nat.not_lt_of_ge (e.le.trans (slot_mono _ _ h)) lo
    have right : m < 43+33*j := by
      by_contra! h
      exact Nat.not_lt_of_ge ((slot_mono _ _ h).trans e.ge) hi
    have f : m ≠ 31+33*j := fun h => first (e.trans (congrArg (P.place l) h))
    have g : m ≠ 33+33*j := fun h => last (e.trans (congrArg (P.place l) h))
    change P.dist l r (kindAt (P.size.countF l) m) = 118
    unfold kindAt
    split_ifs <;> first | omega | rfl
  next => rfl

theorem joint_plain (lo : P.place l (10+33*j) ≤ x) (hi : x < P.startRank l j)
    (first : x ≠ P.place l (10+33*j))
    (codes : ∀ u, u ≤ 3 → x ≠ P.place l (number j u))
    (last : x ≠ P.place l (29+33*j)) : P.listStep l r x = 118 := by
  rw [listStep,Size.kind]
  split
  next eq =>
    let m := (x-P.size.baseLink)/P.size.pitch l
    have e : x = P.place l m := eq
    have left : 10+33*j < m := by
      by_contra! h
      exact first (le_antisymm (e.le.trans (slot_mono _ _ h)) lo)
    have right : m < 29+33*j := by
      by_contra! h
      exact last (le_antisymm (Nat.le_of_lt_succ hi) ((slot_mono _ _ h).trans e.ge))
    have c : ¬ (18 ≤ m%33 ∧ m%33 ≤ 21 ∧ m/33 ≤ P.size.countF l) := by
      intro h
      exact codes (m%33-18) (by omega)
        (e.trans (congrArg (P.place l) (show m = number j (m%33-18) by unfold number; omega)))
    change P.dist l r (kindAt (P.size.countF l) m) = 118
    unfold kindAt
    split_ifs <;> first | omega | rfl
  next => rfl

end Size.Plan
end SquareHP.Rails
