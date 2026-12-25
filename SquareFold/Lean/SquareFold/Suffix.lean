module

public import SquareFold.Subword

/-! Apply the suffix argument to the low, still undecided ranks.
The fixed part comes last in increasing order. No endpoint needs
to be reserved, so both alternatives below omit the extra one. -/
@[expose] public section
namespace SquareFold.Circle
open List Projection Partial
variable {n k r m : ℕ} {l : List ℕ} {c : Fin n → Bool}

def known (n k : ℕ) (l : List ℕ) : Bits :=
  (List.range' k (n-k)).map fun i => decide (i ∈ l)

theorem suffix_eq (acc : ∀ i : Fin n, i.val ∈ l ↔ k ≤ i.val ∧ c i = true) :
    known n k l = (List.ofFn c).drop k := by
  apply List.ext_getElem (by simp [known])
  intro i a b
  simp only [known,getElem_map,getElem_range',one_mul,getElem_drop]
  have h : k+i < n := by simp only [length_drop,length_ofFn] at b; omega
  have e : k+i ∈ l ↔ c ⟨k+i,h⟩ = true := by
    simpa using acc ⟨k+i,h⟩
  simp [e]

theorem take_count (c : Fin n → Bool) (sz : k ≤ n) :
    ((List.ofFn c).take k).count true = (remaining c k).card := by
  induction k with
  | zero => simp [remaining]
  | succ k ih =>
    have h : k < (List.ofFn c).length := by simpa
    rw [take_succ_eq_append_getElem h,count_append,ih (by omega)]
    have q := rem_next c ⟨k,sz⟩
    simpa [count_cons] using q.symm

theorem bool_counts (s : Bits) : s.count true + s.count false = s.length := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b <;> simp at * <;> omega

/-- Every unfinished prefix of weight b contains one of the two
specified two-block subsequences. -/
theorem blocks (s : Bits) (a b i j : ℕ) (ha : a = s.count false) (hb : b = s.count true)
    (lo : 1 ≤ i) (hi : i ≤ a) (_lj : 1 ≤ j) (hj : j ≤ b) :
    (zeros i ++ ones j).Sublist s ∨ (ones (b-j+1) ++ zeros (a-i+1)).Sublist s := by
  obtain ⟨p,q,e,t⟩ := locate s (i-1) (by omega)
  subst s
  simp only [count_append,count_cons_self,count_cons_of_ne (by decide : false ≠ true)] at ha hb
  by_cases h : j ≤ q.count true
  · left
    have x : (zeros i).Sublist (p ++ [false]) := by
      rw [zeros,replicate_sublist_iff,count_append]; simp; omega
    have y : (ones j).Sublist q := replicate_sublist_iff.mpr h
    simpa using x.append y
  · right
    have x : (ones (b-j+1)).Sublist p := replicate_sublist_iff.mpr (by omega)
    have y : (zeros (a-i+1)).Sublist (false :: q) := by
      rw [zeros,replicate_sublist_iff,count_cons_self]
      omega
    exact x.append y

def finish (k r : ℕ) (b : Bool) : Bits :=
  if b then ones r else zeros (k-r)

structure Incomplete (c : Fin n → Bool) (k r : ℕ) (l : List ℕ) : Prop where
  size : k ≤ n
  rem : (remaining c k).card = r
  acc : ∀ i : Fin n, i.val ∈ l ↔ k ≤ i.val ∧ c i = true

namespace Incomplete

theorem counts (p : Incomplete c k r l) :
    let s := (List.ofFn c).take k
    s.count true = r ∧ s.count false = k-r := by
  intro s
  have a : s.count true = r := (take_count c p.size).trans p.rem
  have b := bool_counts s
  have d : s.length = k := by simp [s,min_eq_left p.size]
  exact ⟨a,by omega⟩

theorem single (p : Incomplete c k r l) (b : Bool) :
    (finish k r b ++ known n k l).Sublist (List.ofFn c) := by
  have h : (finish k r b).Sublist ((List.ofFn c).take k) := by
    cases b
    · exact replicate_sublist_iff.mpr p.counts.2.ge
    · exact replicate_sublist_iff.mpr p.counts.1.ge
  rw [suffix_eq p.acc]
  simpa using h.append_right ((List.ofFn c).drop k)

theorem either (p : Incomplete c k r l) {i j : ℕ} (lo : 1 ≤ i) (hi : i ≤ k-r)
    (lj : 1 ≤ j) (hj : j ≤ r) :
    ((zeros i ++ ones j) ++ known n k l).Sublist (List.ofFn c) ∨
    ((ones (r-j+1) ++ zeros (k-r-i+1)) ++ known n k l).Sublist (List.ofFn c) := by
  rw [suffix_eq p.acc]
  rcases blocks _ _ _ _ _ p.counts.2.symm p.counts.1.symm lo hi lj hj with a|b
  · left; simpa using a.append_right ((List.ofFn c).drop k)
  · right; simpa using b.append_right ((List.ofFn c).drop k)

end Incomplete
end SquareFold.Circle
