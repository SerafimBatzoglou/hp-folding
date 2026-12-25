module

public import SquareFold.RowSweep

/-! Completeness of the sweep constraints for a walk between sentinel rows. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP
variable {w : Word} {H : ℕ} {r : ℕ → Row w} {p : Idx w → ℕ × ℕ}

theorem Records.x (a : Records r H p) {i : Idx w} {y : ℕ} (b : y ≤ H)
    (u : (r y i).here) : (r y i).x = (p i).1 := by
  rw [← (a.here y b i).mp u,a.column]

theorem adjacent (h : legal w (sites p)) {i j : Idx w} (t : Consecutive i j) :
    unit (sites p i) (sites p j) := by
  rcases t with e|e
  · exact h.2 _ _ e
  exact (unit_adj _ _).mpr (adj_symm ((unit_adj _ _).mp (h.2 _ _ e)))

theorem Records.ready (a : Records r H p) (h : SquareFold.legal w (sites p)) : Ready r H := by
  constructor
  · intro i
    rw [a.below _ (Nat.zero_le _),a.here _ (Nat.zero_le _)]
    have := a.band i
    omega
  · exact fun i => (a.below H le_rfl i).mpr (a.band i).2
  · intro y b
    constructor
    · intro i
      rw [a.below _ b,a.here _ b]
      omega
    · intro i j u v e
      rw [a.x b u,a.x b v] at e
      apply h.1
      simp only [sites,e,(a.here _ b _).mp u,(a.here _ b _).mp v]
    · intro i j t
      have z := adjacent h t
      simp only [unit,sites] at z
      rw [a.below _ b,a.below _ b,a.here _ b]
      omega
    intro i j t u v
    have z := adjacent h t
    simp only [unit,sites] at z
    rw [a.x b u,a.x b v]
    rw [a.here _ b] at u v
    omega
  intro y b
  constructor
  · intro i
    rw [a.below _ b,a.below _ b.le,a.here _ b.le]
    omega
  intro i j t u v
  have z := adjacent h t
  simp only [unit,sites] at z
  rw [a.x b.le u,a.x b v]
  rw [a.here _ b.le] at u
  rw [a.here _ b] at v
  omega

def read (p : Idx w → ℕ × ℕ) (y : ℕ) : Row w :=
  fun i => ⟨decide ((p i).2 < y),decide ((p i).2 = y),if (p i).2 = y then (p i).1 else 0⟩

theorem records_read (b : ∀ i, 0 < (p i).2 ∧ (p i).2 < H) :
    Records (read p) H p :=
  ⟨b,by simp [read],by simp [read],by simp [read]⟩

theorem ready_iff (a : Records r H p) : Ready r H ↔ legal w (sites p) :=
  ⟨a.legal,a.ready⟩

end SquareFold.Sweep
