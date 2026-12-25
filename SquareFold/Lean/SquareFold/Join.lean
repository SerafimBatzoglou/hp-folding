module

public import SquareFold.Book

/-! Partition a color computation into small, separately checked
proofs. Combining proofs of the two children leaves no gap. -/
@[expose] public section
namespace SquareFold.Circle.Partial

def Complete (n : ℕ) (goal : ℕ → ℕ) (k r : ℕ) (l : List ℕ) :=
  ∃ b : Book n, Book.test goal k r l b = true

namespace Complete
variable {n k r : ℕ} {goal : ℕ → ℕ} {l : List ℕ}

theorem join (z : Complete n goal k (r+1) l) (o : Complete n goal k r (k::l)) :
    Complete n goal (k+1) (r+1) l := by
  obtain ⟨a,h⟩ := z
  obtain ⟨b,e⟩ := o
  exact ⟨.fork a b,by rw [Book.test,Bool.and_eq_true]; exact ⟨h,e⟩⟩

theorem use {m j rad : ℕ} {c : Fin n → Bool} {g : Fin n → ℕ}
    (v : valid m j c g) (low : rad ≤ rim (2*m+j))
    (done : Complete n (request m j rad) n m []) :
    ∃ p : Plan n, p.accepts g = true ∧ need m j (units g) ≤ p.value g := by
  obtain ⟨b,h⟩ := done
  exact Book.sufficient v low b h

end Complete
end SquareFold.Circle.Partial
