module

public import CubicHP.Sequence
public import Mathlib.Order.Interval.Finset.Nat

/-! Add every internal index of a short gap as an anchor. A filled gap
loses one break and cannot create any. Recursing on the break count
gives a bound independent of the unbounded P lengths. -/
@[expose] public section
namespace CubicHP.Ratio.Grid

def breaks (A : Finset ℕ) := A.filter fun i => i+1 ∉ A

def fill (A : Finset ℕ) (a b : ℕ) := A ∪ Finset.Ico a b

variable {A : Finset ℕ} {a b m : ℕ}

theorem Next.fewer (h : Next A a b) (gap : a+1 < b) :
    (breaks (fill A a b)).card < (breaks A).card := by
  have complete (i : ℕ) (p : a ≤ i) (q : i < b) : i+1 ∈ fill A a b := by
    by_cases e : i+1 = b
    · rw [e]
      exact Finset.mem_union_left _ h.2.1
    exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  apply Finset.card_lt_card
  constructor
  · intro i hi
    obtain ⟨mem,bad⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨?_,fun e => bad (Finset.mem_union_left _ e)⟩
    rcases Finset.mem_union.mp mem with p|p
    · exact p
    obtain ⟨p,q⟩ := Finset.mem_Ico.mp p
    exact (bad (complete i p q)).elim
  intro sub
  have l : a ∈ breaks A := Finset.mem_filter.mpr ⟨h.1,fun e => by
    have := h.2.2.2 (a+1) e
    omega⟩
  exact (Finset.mem_filter.mp (sub l)).2 (complete a le_rfl h.2.2.1)

theorem fill_size (h : A.card ≤ m) (short : b < a+cutoff m) :
    (fill A a b).card ≤ m+cutoff m := by
  apply (Finset.card_union_le _ _).trans
  rw [Nat.card_Ico]
  omega

def reserve (m : ℕ) : ℕ → ℕ
  | 0 => m * cutoff m
  | t+1 => max (m * cutoff m) (reserve (m + cutoff m) t)

theorem spaced_superset (m t : ℕ) (A : Finset ℕ) (h : A.card ≤ m) (d : (breaks A).card ≤ t) :
    ∃ k C, A ⊆ C ∧ C.card ≤ k ∧ Spaced C k ∧ k * cutoff k ≤ reserve m t := by
  induction t generalizing m A with
  | zero =>
    refine ⟨m,A,Finset.Subset.refl _,h,?_,le_rfl⟩
    intro a b g
    have := g.2.2.1
    by_cases e : b = a+1
    · exact .inl e
    have := g.fewer (by omega)
    omega
  | succ t ih =>
    rw [reserve]
    by_cases e : Spaced A m
    · exact ⟨m,A,Finset.Subset.refl _,h,e,le_max_left _ _⟩
    unfold Spaced at e
    push Not at e
    obtain ⟨a,b,g,ne,short⟩ := e
    have := g.2.2.1
    have f := g.fewer (by omega)
    obtain ⟨k,C,s,p,q,l⟩ := ih (m+cutoff m) (fill A a b) (fill_size h short) (by omega)
    exact ⟨k,C,fun _ hi => s (Finset.mem_union_left _ hi),p,q,l.trans (le_max_right _ _)⟩

theorem uniform (v : Track) {n : ℕ} (w : Original v n)
    (z : 0 ∈ A) (last : n ∈ A) (h : A.card ≤ m) (sub : ∀ i ∈ A, i ≤ n) :
    ∃ u, Original u n ∧ Short (reserve m m) (steps u n) ∧
      ∀ i ∈ A, ∀ j ∈ A, Step (v i) (v j) → Step (u i) (u j) := by
  have d := (Finset.card_filter_le A (fun i => i+1 ∉ A)).trans h
  obtain ⟨k,C,s,p,q,l⟩ := spaced_superset m m A h d
  obtain ⟨L⟩ := Layout.exists_of_card v p
  obtain ⟨u,r,f,t,g⟩ := L.sequence w (s z) q n le_rfl (s last)
  have c := (Finset.card_filter_le C (· < n)).trans p
  refine ⟨u,⟨f,r.step⟩,t.mono ((Nat.mul_le_mul_right _ c).trans l),?_⟩
  intro i hi j hj e
  rw [g i (s hi) (sub i hi),g j (s hj) (sub j hj)]
  exact L.retain (s hi) e

end CubicHP.Ratio.Grid
