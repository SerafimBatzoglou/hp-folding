module

public import SquareFold.TokenSlots

/-! In any aligned window the opposite rank can go up at most
one per column. A marked run thus supplies centers only on an
initial segment, for either consistent tie priority. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β : Type} {A B : List (Slot α β)} {L : List (α ⊕ β)}

structure Climb (A : List (Slot α β)) : Prop where
  limit : ∀ i (h : i < A.length), A[i].rank ≤ i
  rise : ∀ i j (a : i < A.length) (b : j < A.length), i ≤ j →
    A[j].rank + i ≤ A[i].rank + j

theorem Climb.append (l : Climb A) (r : Climb B) : Climb (A++B) where
  limit i h := by
    by_cases a : i < A.length
    · rw [List.getElem_append_left a]
      exact l.limit i a
    have b : i-A.length < B.length := by rw [List.length_append] at h; omega
    rw [List.getElem_append_right (by omega)]
    exact (r.limit _ b).trans (Nat.sub_le _ _)
  rise i j a b ij := by
    by_cases y : j < A.length
    · have x : i < A.length := by omega
      rw [List.getElem_append_left x,List.getElem_append_left y]
      exact l.rise _ _ x y ij
    have v : j-A.length < B.length := by rw [List.length_append] at b; omega
    rw [List.getElem_append_right (by omega : A.length ≤ j)]
    by_cases x : i < A.length
    · rw [List.getElem_append_left x]
      have := r.limit _ v
      omega
    have u : i-A.length < B.length := by rw [List.length_append] at a; omega
    rw [List.getElem_append_right (by omega)]
    have := r.rise _ _ u v (by omega)
    omega

theorem column_rank (p : Piece α β) (i : ℕ) (h : i < (columns p).length) :
    (columns p)[i].rank = i := by
  cases i with
  | zero => rfl
  | succ k =>
    simp only [columns,List.length_cons] at h
    exact (mark_at (L := p.run) (i := k) (by omega)).1

theorem climbs (ps : List (Piece α β)) : Climb (ps.flatMap columns) := by
  induction ps with
  | nil => exact ⟨by simp,by simp⟩
  | cons p ps ih =>
    have h : Climb (columns p) := by
      refine ⟨fun i m => (column_rank p i m).le,?_⟩
      intro i j a b _
      rw [column_rank p i a,column_rank p j b,Nat.add_comm]
    exact h.append ih

theorem doubled (L : List (α ⊕ β)) : Climb (row L ++ row L) :=
  (climbs (pieces L)).append (climbs (pieces L))

def supplies (priority : Bool) (ours theirs : ℕ) :=
  ours < theirs ∨ (priority = true ∧ ours = theirs)

theorem Climb.initial (h : Climb A) (prio : Bool) {d i j : ℕ} (l : i ≤ j)
    (a : d+i < A.length) (b : d+j < A.length)
    (late : supplies prio (j+1) A[d+j].rank) : supplies prio (i+1) A[d+i].rank := by
  have := h.rise _ _ a b (by omega)
  unfold supplies at *
  cases prio <;> simp only [Bool.false_eq_true,false_and,or_false,true_and] at * <;> omega

theorem separated {d i j : ℕ} {x : α} {y : β} {priority : Bool}
    (h : Balanced L) (c : Climb A) (a : d+i < A.length) (b : d+j < A.length)
    (useX : supplies priority (i+1) A[d+i].rank)
    (useY : ¬ supplies priority (j+1) A[d+j].rank)
    (xi : (xs L)[i]? = some x) (yj : (ys L)[j]? = some y) :
    i < j ∧ ∃ U V W t, L=U++(.inr t::V)++(.inr y::W) ∧ (xs U)[i]? = some x := by
  have lt : i < j := by
    by_contra! e
    exact useY (c.initial priority e b a useX)
  exact ⟨lt,h.between lt xi yj⟩

end SquareFold.Alignment
