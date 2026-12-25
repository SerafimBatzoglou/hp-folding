module

public import SquareFold.Decision

/-! Validate an entire class of colorings. At a split, inspect the
last undecided rank. The two subbooks cover both colors. -/
@[expose] public section
namespace SquareFold.Circle.Partial

variable {n m j : ℕ} {c : Fin n → Bool} {g : Fin n → ℕ}

def remaining (c : Fin n → Bool) (k : ℕ) :=
  Finset.univ.filter fun i => i.val < k ∧ c i = true

theorem rem_bound (c : Fin n → Bool) (k : ℕ) : (remaining c k).card ≤ k := by
  have h : (remaining c k).card ≤ (Finset.range k).card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.1
    · exact Fin.val_injective.injOn
  simpa only [Finset.card_range] using h

theorem rem_next (c : Fin n → Bool) (i : Fin n) :
    (remaining c (i.val+1)).card = (remaining c i.val).card + (if c i then 1 else 0) := by
  have eq : remaining c (i.val+1) =
      if c i then insert i (remaining c i.val) else remaining c i.val := by
    split
    · ext a
      simp only [remaining,Finset.mem_filter,Finset.mem_insert,Finset.mem_univ,true_and]
      by_cases ac : a=i
      · subst a; simp [*]
      have ne : a.val ≠ i.val := fun h => ac (Fin.ext h)
      exact ⟨fun h => Or.inr ⟨by omega,h.2⟩,fun h =>
        ⟨Nat.lt_succ_of_lt (h.resolve_left ac).1,(h.resolve_left ac).2⟩⟩
    · ext a
      simp only [remaining,Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases ac : a=i
      · subst a; simp [*]
      have ne : a.val ≠ i.val := fun h => ac (Fin.ext h)
      exact and_congr_left fun _ => by omega
  rw [eq]
  split
  · rw [Finset.card_insert_of_notMem (by simp [remaining])]
  · rfl

inductive Book (n : ℕ) where
  | dead
  | row (t : Tree n)
  | fork (zero one : Book n)

namespace Book

def test (goal : ℕ → ℕ) : ℕ → ℕ → List ℕ → Book n → Bool
  | k,r,_,dead => decide (k < r)
  | _,r,l,row t => decide (r=0) && t.test goal (fun i => decide (i.val ∈ l)) empty
  | k+1,r+1,l,fork z o => test goal k (r+1) l z && test goal k r (k::l) o
  | _,_,_,fork _ _ => false

theorem checked {rad : ℕ} (v : valid m j c g) (low : rad ≤ rim (2*m+j))
    {k r : ℕ} (sz : k ≤ n) (rem : (remaining c k).card = r)
    {l : List ℕ} (acc : ∀ i : Fin n, i.val ∈ l ↔ k ≤ i.val ∧ c i = true)
    {b : Book n} (ok : test (request m j rad) k r l b = true) :
    ∃ p : Plan n, p.accepts g = true ∧ need m j (units g) ≤ p.value g := by
  induction b generalizing k r l with
  | dead =>
    rw [test,decide_eq_true_eq] at ok
    have := rem_bound c k
    omega
  | row t =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at ok
    have e : remaining c k = ∅ := Finset.card_eq_zero.mp (rem.trans ok.1)
    have eq : (fun i : Fin n => decide (i.val ∈ l)) = c := by
      funext i
      have h : c i = true → k ≤ i.val := by
        intro ci
        by_contra small
        have hi : i ∈ remaining c k := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,lt_of_not_ge small,ci⟩
        rw [e] at hi
        exact Finset.notMem_empty i hi
      simp [acc,and_iff_right_of_imp h]
    have hit := ok.2
    rw [eq] at hit
    exact Tree.enough v low _ hit
  | fork z o left right =>
    cases k with
    | zero => cases r <;> simp [test] at ok
    | succ k =>
      cases r with
      | zero => simp [test] at ok
      | succ r =>
        rw [test,Bool.and_eq_true] at ok
        let a : Fin n := ⟨k,sz⟩
        have q : (remaining c (k+1)).card =
            (remaining c k).card + (if c a then 1 else 0) := rem_next c a
        by_cases h : c a = true
        · rw [ite_eq_left h] at q
          refine right (by omega) (by omega) ?_ ok.2
          intro i
          rw [List.mem_cons,acc]
          by_cases e : i.val=k
          · have eq : i=a := Fin.ext e
            simp [eq,h,show a.val=k from rfl]
          exact ⟨fun t => ⟨by omega,(t.resolve_left e).2⟩,
            fun t => Or.inr ⟨by omega,t.2⟩⟩
        rw [ite_eq_right h] at q
        refine left (by omega) (by omega) ?_ ok.1
        intro i
        rw [acc]
        exact and_congr_left fun ci => by
          have ne : i.val ≠ k := fun e => h ((congrArg c (show i=a from Fin.ext e)).symm.trans ci)
          omega

theorem sufficient {rad : ℕ} (v : valid m j c g) (low : rad ≤ rim (2*m+j))
    (b : Book n) (ok : test (request m j rad) n m [] b = true) :
    ∃ p : Plan n, p.accepts g = true ∧ need m j (units g) ≤ p.value g := by
  apply checked v low le_rfl _ _ ok
  · simpa only [remaining,Fin.isLt,true_and] using v.2.1
  · intro i
    simp [not_le_of_gt i.isLt]

end Book
end SquareFold.Circle.Partial
