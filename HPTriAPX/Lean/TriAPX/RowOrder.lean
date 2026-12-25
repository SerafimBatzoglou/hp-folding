module
public import TriAPX.Allocation

/-! A concrete order for the clause and its two groups of short rows.
The starting number is arbitrary so consecutive levels can be concatenated. -/
@[expose] public section
namespace TriAPX.Formula
variable {n : ℕ}

def within : Option Advance → ℕ
  | none => 0
  | some (b,j) => 1+23*b.val+j.val

theorem within_range (x : Option Advance) : within x < 47 := by
  rcases x with _|⟨b,j⟩
  · decide +kernel
  change 1+23*b.val+j.val < 47
  omega

theorem within_unique : Function.Injective within := by
  rintro (_|⟨b,j⟩) (_|⟨a,k⟩) h <;> simp only [within] at h
  · rfl
  · omega
  · omega
  have e : b = a := Fin.ext (by omega)
  have g : j = k := Fin.ext (by omega)
  rw [e,g]

def rowsAt (n offset : ℕ) : Rows n where
  number i := offset+47*i.1.val+within i.2
  unique := by
    intro i j h
    change offset+47*i.1.val+within i.2 = offset+47*j.1.val+within j.2 at h
    have := within_range i.2
    have := within_range j.2
    exact Prod.ext (Fin.ext (by omega)) (within_unique (by omega))

theorem rowsAt_range (offset : ℕ) (i : RowId n) :
    offset ≤ (rowsAt n offset).number i ∧ (rowsAt n offset).number i < offset+47*n := by
  have := within_range i.2
  simp only [rowsAt]
  omega

/-- A turn between two successive clause groups actually has both owners. -/
theorem shared_turn (offset : ℕ) (i j : Fin n) (h : i.val+1 = j.val) :
    {i,j} ⊆ (rowsAt n offset).onTurn (offset+47*j.val) := by
  have a := (rowsAt n offset).incident (i := (i,some (1,22))) (t := offset+47*j.val)
    (Or.inr (by change offset+47*i.val+46+1 = offset+47*j.val; omega))
  have b := (rowsAt n offset).incident (i := (j,none)) (t := offset+47*j.val) (Or.inl rfl)
  exact Finset.insert_subset a (Finset.singleton_subset_iff.mpr b)

end TriAPX.Formula
