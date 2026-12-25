module

public import Mathlib.Data.List.Sublists

/-! Section 3.4. Combinatorial soundness of prefix pruning.
A suffix here omits the reserved terminal one. -/
@[expose] public section
namespace SquareFold.Projection
open List

abbrev Bits := List Bool
abbrev zeros (n : ℕ) := replicate n false
abbrev ones (n : ℕ) := replicate n true

theorem locate (s : Bits) (i : ℕ) (h : i < s.count false) :
    ∃ l r : Bits, s = l ++ false :: r ∧ l.count false = i := by
  induction s generalizing i with
  | nil => simp at h
  | cons b s ih =>
    cases b with
    | true =>
      rw [count_cons_of_ne (by decide : true ≠ false)] at h
      obtain ⟨l,r,e,n⟩ := ih i h
      exact ⟨true :: l,r,by simp [e],by simp [n]⟩
    | false =>
      rw [count_cons_self] at h
      cases i with
      | zero => exact ⟨[],s,rfl,rfl⟩
      | succ i =>
        obtain ⟨l,r,e,n⟩ := ih i (by omega)
        exact ⟨false :: l,r,by simp [e],by simp [n]⟩

def complete (p s : Bits) := p ++ (s ++ [true])

theorem simple (p s : Bits) :
    (p ++ ones (s.count true+1)).Sublist (complete p s) ∧
    (p ++ (zeros (s.count false) ++ [true])).Sublist (complete p s) := by
  unfold complete
  constructor
  · apply Sublist.append_left
    rw [ones,replicate_sublist_iff,count_append]
    simp
  · apply Sublist.append_left
    apply Sublist.append_right
    exact replicate_sublist_iff.mpr le_rfl

/-- The two projections are alternatives. The test must prove both. -/
theorem alternatives (p s : Bits) (a b i j : ℕ)
    (ha : a = s.count false) (hb : b = s.count true+1)
    (hi : 1 ≤ i) (hia : i ≤ a) (hjb : j ≤ b) :
    (p ++ (zeros i ++ ones j)).Sublist (complete p s) ∨
    (p ++ (ones (b-j+1) ++ (zeros (a-i+1) ++ [true]))).Sublist (complete p s) := by
  obtain ⟨l,r,e,n⟩ := locate s (i-1) (by omega)
  subst s
  simp only [count_append,count_cons_self,count_cons_of_ne (by decide : false ≠ true)] at ha hb
  by_cases h : j ≤ r.count true+1
  · left
    apply Sublist.append_left
    have x : (zeros i).Sublist (l ++ [false]) := by
      rw [zeros,replicate_sublist_iff,count_append]
      simp
      omega
    have y : (ones j).Sublist (r ++ [true]) := by
      rw [ones,replicate_sublist_iff,count_append]
      simpa using h
    simpa using x.append y
  · right
    apply Sublist.append_left
    have x : (ones (b-j+1)).Sublist l := replicate_sublist_iff.mpr (by omega)
    have y : (zeros (a-i+1)).Sublist (false :: r) := by
      rw [zeros,replicate_sublist_iff,count_cons_self]
      omega
    simpa using x.append (y.append_right [true])

/-- Reusable pruning rule. A successful certificate on a sublist has
to apply to the concrete completion including every unselected site. -/
theorem prune (ok : Bits → Prop) (p s : Bits) (a b i j : ℕ)
    (ha : a = s.count false) (hb : b = s.count true+1)
    (hi : 1 ≤ i) (hia : i ≤ a) (hjb : j ≤ b)
    (test : ok (p ++ ones b) ∨ ok (p ++ (zeros a ++ [true])) ∨
      (ok (p ++ (zeros i ++ ones j)) ∧
       ok (p ++ (ones (b-j+1) ++ (zeros (a-i+1) ++ [true]))))) :
    ∃ q, q.Sublist (complete p s) ∧ ok q := by
  obtain ⟨x,y⟩ := simple p s
  rw [← hb] at x
  rw [← ha] at y
  rcases test with t|t|⟨t,u⟩
  · exact ⟨_,x,t⟩
  · exact ⟨_,y,t⟩
  rcases alternatives p s a b i j ha hb hi hia hjb with h|h
  · exact ⟨_,h,t⟩
  · exact ⟨_,h,u⟩

end SquareFold.Projection
