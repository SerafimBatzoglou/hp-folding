module

public import CubicHP.RowHistory

/-! The only local price comparison left is finite. No quantification
over times, words, or unbounded optimization inputs in the test. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan

structure Short (r : Row) (b : Fin 2) (flag : Bool) : Prop where
  start : r.mass 0 = 0
  length : r.len ≤ 190
  nonempty : b.val < r.len
  history : flag = true → b.val = 1
  sorted : ∀ j < r.len, r.mass j ≤ r.mass (j+1)
  capacity : ∀ j ≤ r.len, 3*r.mass j ≤ 5*(j-b.val)
  last : 0 < r.y (r.len-1)
  supply : ∀ z, 0 < z → z ≤ r.len → ∃ m ≤ z,
    5*z < 8*m ∧ r.mass (r.len-z+m-1) + m ≤ r.mass r.len

structure Failure (r : Row) (b : Fin 2) (flag : Bool) (s : Fin 4) : Prop extends Short r b flag where
  mark : ∃ j < r.len, 3 ≤ r.y j
  positive : 0 < best r 0 s.val r.len
  unpaid : fees r flag b.val r.len + 10 * best r 0 s.val r.len ≤ 3 * r.mass r.len

def FiniteLocal : Prop :=
  ∀ (r : Row) (b : Fin 2) (flag : Bool) (s : Fin 4), ¬Failure r b flag s

noncomputable section
open Suffix Mixed
open scoped Classical

variable {p : ℕ → Prop} {i n N loan : ℕ}

theorem Small.sorted (a : Small p i n loan) (t : ℕ → ℕ) (k : ℕ)
    (h : k < sites p i n + loan) :
    (row p t i n loan).mass k ≤ (row p t i n loan).mass (k+1) := by
  by_cases b : k < loan
  · rw [a.start t b.le]; omega
  have := a.position t (le_of_not_gt b) h.le
  have := a.position t (show loan ≤ k+1 by omega) h
  have := a.gap t (le_of_not_gt b) h
  omega

theorem short_of_mark (a : Balanced p N) (h : Small p (prev p n) n loan)
    (t : ℕ → ℕ) (l : n ≤ N) (e : loan = reserve (prev p n) n (incoming p t n))
    (b : sites p (prev p n) n + loan ≤ 190)
    (m : ∃ j < sites p (prev p n) n, 3 ≤ amount p (prev p n) n j) :
    Short (row p t (prev p n) n loan) ⟨loan,by have := h.loan_le; omega⟩
      (decide (singleton p (prev p n))) := by
  have g := h.piece.counts
  obtain ⟨j,hj,d⟩ := m
  have hmass := shifted_y h t hj
  have three : 3 ≤ targets p (prev p n) n := by
    have q := h.mass t (by omega : j+loan+1 ≤ sites p (prev p n) n + loan)
    have r : total p (prev p n) n loan (j+loan+1) ≤ targets p (prev p n) n := by
      unfold total
      by_cases u : j+loan+1 < sites p (prev p n) n + loan
      · obtain ⟨x,y,_⟩ := h.valid u
        have := target_add p x y.le
        omega
      rw [h.last (by omega)]
    unfold Row.y at hmass
    omega
  have := delta (p := p) h.piece.lt.le
  have := h.loan_le
  have ee : prev p n + 1 < n := by omega
  constructor
  · exact h.start t (Nat.zero_le _)
  · rwa [h.len]
  · rw [h.len]; exact Nat.lt_add_of_pos_left g.1
  · intro z
    exact e.trans (external a l (of_decide_eq_true z) ee t)
  · rw [h.len]; exact h.sorted t
  · rw [h.len]; exact fun _ => h.capacity t
  · rw [h.len]; exact h.tail t ee
  · rw [h.len,h.finish]
    intro z pos le
    have x : prev p n < n-z := by omega
    have y : n-z < n := by omega
    have := h.piece.tail x y
    have := delta (p := p) x.le
    have := delta (p := p) y.le
    have := target_add p x.le y.le
    refine ⟨targets p (n-z) n,by omega,by omega,?_⟩
    have c := h.before t x y.le (k := sites p (prev p n) n+loan-z+targets p (n-z) n-1)
      (by omega)
    omega

theorem small_valid (proof : FiniteLocal) (a : Balanced p N) (t : ℕ → ℕ) :
    Double.Small p N (price p) (decidePiece p t (price p)) := by
  intro n pos l bound
  let u := incoming p t n
  let b := reserve (prev p n) n u
  let d := decidePiece p t (price p) n u
  have piece := a.piece pos l
  have h : Small p (prev p n) n b := shape piece bound u
  change Double.Good p n u d
  by_cases long : 191 ≤ Double.size p n + b
  · exact long_good piece bound long t (price p)
  obtain ⟨m,x,z⟩ := returned piece bound t (price p) u
  refine ⟨m,x,z,?_⟩
  change Local (credit u) ⟨targets p (prev p n) n,price p n,d.payment⟩
  simp only [Local]
  split
  · rename_i zero
    exact zero_due a t l pos bound zero
  · rename_i nz
    by_contra! bad
    have mark : ∃ j < sites p (prev p n) n, 3 ≤ amount p (prev p n) n j := by
      by_contra! e
      have paid : 3*targets p (prev p n) n ≤ price p n :=
        no_marks h (fun j hj => Nat.le_of_lt_succ (e j hj))
      omega
    let flag := decide (singleton p (prev p n))
    let r := row p t (prev p n) n b
    let s := phase u b
    have len : r.len = Double.size p n + b := h.len t
    have cost : fees r flag b r.len = price p n := by
      rw [len]
      exact h.fees_exact t decide_eq_true_iff le_rfl
    have val : d.payment = best r 0 s.val r.len := by
      rw [len]
      exact payment piece bound _ _ _
    have total : r.mass r.len = targets p (prev p n) n := by
      rw [len]; exact h.finish t
    have q := short_of_mark a h t l rfl (by change Double.size p n + b ≤ 190; omega) mark
    apply proof r ⟨b,by have := h.loan_le; omega⟩ flag s
    refine ⟨q,?_,by omega,?_⟩
    · obtain ⟨j,hj,w⟩ := mark
      exact ⟨j+b,by rw [h.len]; omega,by rwa [shifted_y h t hj]⟩
    · change fees r flag b r.len + 10*best r 0 s.val r.len ≤ 3*r.mass r.len
      omega

end
end CubicHP.Ratio.LocalPlan
