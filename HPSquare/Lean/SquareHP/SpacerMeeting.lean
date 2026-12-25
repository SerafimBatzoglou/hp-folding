module

public import SquareHP.SpacerBounds

/-! A meeting at shallow height must have longitudinal coordinate
    exactly the common endpoint. Its row then identifies the lane. -/
@[expose] public section
namespace SquareHP.Draw.Horizontal
variable {c : Times} {S : ℕ → Regions} (H : Horizontal c S)
  {i j r t : ℕ} {p : Site}
include H

theorem low_overlap (lt : i < j) (x : (c 2 i:ℤ) ≤ p.1 ∧ p.1 ≤ c 2 (i+1))
    (y : (c 2 j:ℤ) ≤ p.1 ∧ p.1 ≤ c 2 (j+1)) :
    i+1 = j ∧ p.1 = c 2 j := by
  have m := H.mono 2 (by decide)
  have w := m.monotone (show i+1 ≤ j by omega)
  have eq : c 2 (i+1) = c 2 j := by omega
  exact ⟨m.injective eq,by omega⟩

theorem pin (a : r ≤ 4) (b : t ≤ 4) (u : liftRegions c S i r p)
    (v : liftRegions c S j t p) (adj : i+1 = j) (x : p.1 = c 2 j) (y : band p) :
    r = t ∧ p = point c r j := by
  subst j
  have eq : p = point c p.2.toNat (i+1) := Prod.ext x (Int.toNat_of_nonneg y.1).symm
  have e : p.2.toNat ≤ 4 := by unfold band at y; omega
  have l := (H.step i).exclusive r a _ e p u (eq.symm ▸ H.at_end e)
  have m := (H.step (i+1)).exclusive t b _ e p v (eq.symm ▸ H.at_start e)
  exact ⟨l.trans m.symm,by rw [l]; exact eq⟩

theorem clearance {a b h : ℕ}
    (short : ∀ k, a ≤ k → k < b → ∀ r, r ≤ 4 → ∀ p, liftRegions c S k r p →
      shallow h p → (c 2 k:ℤ) ≤ p.1 ∧ p.1 ≤ c 2 (k+1))
    (spaced : ∀ k, a ≤ k → k+1 < b → ∀ r, r ≤ 4 → ∀ t, t ≤ 4 →
      ∀ p, liftRegions c S k r p → liftRegions c S (k+1) t p → band p)
    (high : ∀ i j, a ≤ i → i < j → j < b → ∀ r, r ≤ 4 → ∀ t, t ≤ 4 →
      ∀ p, liftRegions c S i r p → liftRegions c S j t p → shallow h p) :
    Compatible (point c) a b (liftRegions c S) := by
  intro i j lo lt hi r l t m p u v
  have n := high i j lo lt hi r l t m p u v
  obtain ⟨e,x⟩ := H.low_overlap lt (short i lo (by omega) r l p u n)
    (short j (by omega) hi t m p v n)
  refine ⟨e,H.pin l m u v e x ?_⟩
  subst j
  exact spaced i lo hi r l t m p u v

end SquareHP.Draw.Horizontal
