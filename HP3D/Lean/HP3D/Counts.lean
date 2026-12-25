module

public import HP3D.Windows

/-! Transfer the FCC contact identity to four one-dimensional counts. -/
@[expose] public section
namespace HP3D
open FccHP Letter

def hydrophobic : Test := fun _ c _ => if c = H then 1 else 0

def begins : Test := fun p c _ => if c = H ∧ p ≠ some H then 1 else 0

def marks : Test := fun p c n => if c = H then crosses c p + crosses c n else 0

def doubles : Test := fun p c n => if crosses c p + crosses c n = 2 then 1 else 0

theorem h_tally (w : Word) : (hs w).card = tally hydrophobic none w := by
  simp [hs, tally, hydrophobic]

theorem runs_tally (w : Word) : runs w = tally begins none w := by
  have e (i : Idx w) : prevH i = ∅ ↔ left none w i.val ≠ some H := by
    rw [Ne, left_iff, Finset.eq_empty_iff_forall_notMem]
    simp only [prevH, Finset.mem_filter, mem_hs]
    exact ⟨fun a ⟨j,b,c⟩ => a j ⟨c,b⟩, fun a j h => a ⟨j,h.2,h.1⟩⟩
  simp only [runs, tally, begins, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_id, mul_one, hs, Finset.filter_filter, e]

theorem marks_tally (w : Word) : marksCount w = tally marks none w := by
  simp only [marksCount, hs, Finset.sum_filter, alt_card, tally, marks]

theorem doubles_tally (w : Word) : doubleCount w = tally doubles none w := by
  simp [doubleCount, alt_card, tally, doubles]

theorem balance {w : Word} (f : Fold w) :
    f.deficit + 4 * f.score + 6 * tally marks none w =
    20 * tally hydrophobic none w + 4 * tally begins none w + 3 * tally doubles none w := by
  rw [← marks_tally, ← h_tally, ← runs_tally, ← doubles_tally, f.budget]

end HP3D
