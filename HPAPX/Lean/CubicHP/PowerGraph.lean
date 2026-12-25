module

public import CubicHP.Conjugation

/-! Use the same seed at every step. Each new port specifies four
    independent seed moves, so the degree remains fixed. -/
@[expose] public section
namespace CubicHP.Mix

variable {D : ℕ} {A B : Type} (H : Moves B A)
  (digits : B ≃ Fin D) (pack : B ≃ (A × A) × (A × A))

def grow (j : ℕ) : Fin (D^j) × B ≃ Fin (D^(j+1)) :=
  ((Equiv.prodCongr (Equiv.refl _) digits).trans finProdFinEquiv).trans
    (finCongr (pow_succ D j).symm)

def tower : (j : ℕ) → Moves (Fin (D^j)) B
  | 0 => fun _ => Equiv.refl _
  | j+1 =>
    let step := zigzag (tower j) H
    rename ((compose step step) ∘ pack) (grow digits j)

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
theorem tower_bound (small : Shrinks H (1/32)) (j : ℕ) :
    Shrinks (tower H digits pack j) (1/16) := by
  induction j with
  | zero => exact singleton (fun _ => Equiv.refl _)
  | succ j ih =>
    rw [tower]
    exact renumber _ _ (relabel_bound _ _ (squared _ H ih small))

end CubicHP.Mix
