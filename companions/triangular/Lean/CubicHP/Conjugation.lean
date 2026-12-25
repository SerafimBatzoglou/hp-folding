module

public import CubicHP.Zigzag

/-! Changing vertex names and port numbers preserves the energy
    bound. Use the natural product numbering to recurse on graph sizes. -/
@[expose] public section
namespace CubicHP.Mix

variable {V W A B : Type}

def rename (G : Moves V A) (e : V ≃ W) : Moves W A :=
  fun a => (e.symm.trans (G a)).trans e

variable [Fintype V] [Fintype W] [Fintype A] [Fintype B] {c : ℚ}

theorem renumber (G : Moves V A) (e : V ≃ W) (h : Shrinks G c) : Shrinks (rename G e) c := by
  intro f bal
  have z : balanced (f ∘ e) := (Equiv.sum_comp e f).trans bal
  have eq : (walk (rename G e) f) ∘ e = walk G (f ∘ e) := by
    funext x
    simp [walk,rename]
  have E (g : W → ℚ) : energy (g ∘ e) = energy g := Equiv.sum_comp e (fun x => g x ^ 2)
  rw [← E (walk _ f),eq,← E f]
  exact h _ z

theorem relabel_bound (G : Moves V A) (e : B ≃ A) (h : Shrinks G c) :
    Shrinks (G ∘ e) c := by
  intro f bal
  rw [relabel]
  exact h _ bal

theorem singleton (G : Moves (Fin 1) A) [Nonempty A] : Shrinks G (1/16) := by
  intro f bal
  have z : f = 0 := by
    funext i
    rw [Subsingleton.elim i 0]
    simpa [balanced] using bal
  simp [z]

end CubicHP.Mix
