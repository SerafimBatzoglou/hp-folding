module

public import Mathlib.Data.Int.Basic

/-! Slab-index traces between successive word triples. This is the
    discrete path lemma, separate from extracting traces from coordinates. -/
@[expose] public section
namespace CubicHP.Gate

abbrev Step (a b : ℤ) := b = a+1 ∨ b = a-1

/-- The current slab comes first. Only inner slabs can contribute
    dimers. Traversal stops at the first triple, on either side. -/
inductive Trace (k : ℕ) : ℤ → ℕ → List ℤ → ℤ → Prop
  | stop {x} (endpt : x = 0 ∨ x = (k : ℤ) + 1) : Trace k x 0 [] x
  | step {x y q l z} (inner : 1 ≤ x ∧ x ≤ (k : ℤ)) (move : Step x y)
      (tail : Trace k y q l z) : Trace k x (q+1) (x::l) z

abbrev Read (k q : ℕ) (l : List ℤ) (z : ℤ) := Trace k 1 q l z

variable {k q : ℕ} {x z : ℤ} {l : List ℤ}

theorem Trace.length (p : Trace k x q l z) : l.length = q := by
  induction p with
  | stop => rfl
  | step _ _ _ ih => simp [ih]

theorem Trace.endpoint (p : Trace k x q l z) : z = 0 ∨ z = (k : ℤ)+1 := by
  induction p with
  | stop e => exact e
  | step _ _ _ ih => exact ih

theorem Trace.parity (p : Trace k x q l z) :
    z ≤ x+q ∧ (z - x - (q : ℤ)) % 2 = 0 := by
  induction p with
  | stop => simp
  | step _ d _ ih => unfold Step at d; omega

theorem zero (p : Read k 0 l z) : k = 0 ∧ l = [] ∧ z = 1 := by
  cases p with
  | stop e => exact ⟨by omega,rfl,rfl⟩

theorem one (p : Read k 1 l z) :
    1 ≤ k ∧ l = [1] ∧ (z = 0 ∨ (k = 1 ∧ z = 2)) := by
  cases p with
  | step a d t =>
    cases t with
    | stop e => unfold Step at d; exact ⟨by omega,rfl,by omega⟩

theorem two (p : Read k 2 l z) :
    k = 2 ∧ l = [1,2] ∧ z = 3 := by
  cases p with
  | step a d t =>
    cases t with
    | step b e u =>
      cases u with
      | stop f =>
        unfold Step at d e
        rename_i y
        have h : y = 2 := by omega
        exact ⟨by omega,by simp [h],by omega⟩

theorem four (p : Read k 4 l z) :
    (k = 2 ∧ l = [1,2,1,2] ∧ z = 3) ∨
    (k = 4 ∧ l = [1,2,3,4] ∧ z = 5) := by
  cases p with
  | step a d t =>
    cases t with
    | step b e u =>
      cases u with
      | step c f v =>
        cases v with
        | step h g w =>
          cases w with
          | stop last =>
            unfold Step at d e f g
            simp only [List.cons.injEq, and_true, true_and]
            omega

end CubicHP.Gate
