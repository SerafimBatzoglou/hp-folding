module

public import HP3D.CompactRatePair

/-! Assemble the four triangular blocks without assuming that diagonal or zero-price cases vanish. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Rate
open HP3D.Profile.Compact.Scan
open HP3D.Profile.Compact.Pattern
open HP3D.Wide AuditRow
def segment (iso : Bool) (b : Raw) (H : Kernel) (lo hi : ℕ) :=
  ∀ i j : Fin 67, lo ≤ i.val → i.val < hi → i.val ≤ j.val → claim iso b H i j

def testBlock (k n m lo len : ℕ) (iso : Bool) (b : Raw) (H : Rows)
    (d : Vector.Matrix) (a : ℕ → Dual.Form) (u : ℕ → ℕ → Ticket) :=
  ∀ i : Fin len, ∀ j : Fin 67, lo+i.val ≤ j.val →
    AuditRow.test k n m d a (u (lo+i.val) j.val) (balance k n 1762800000 iso b H (lo+i.val) j.val)
      = true

theorem checked {k n m lo len : ℕ} {iso : Bool} {b : Raw} {H : Rows}
    {d : Vector.Matrix} {a : ℕ → Dual.Form} {u : ℕ → ℕ → Ticket} {z : ℕ → ℝ}
    (p : AuditRow.Ready z m d a) (t : testBlock k n m lo len iso b H d a u) :
    segment iso b (realize 1762800000 H z) lo (lo+len) := by
  intro i j l h g
  let r : Fin len := ⟨i.val-lo,by omega⟩
  have v := t r j
  rw [show lo+r.val = i.val by dsimp [r]; omega] at v
  exact certify (by decide) p (v g)

theorem join {iso : Bool} {b : Raw} {H : Kernel}
    (a : segment iso b H 0 10) (c : segment iso b H 10 21)
    (d : segment iso b H 21 35) (e : segment iso b H 35 67) :
    PairBound (routes iso) (mapping iso) H (coeffs b) := by
  have u (i j : Fin 67) (t : i.val ≤ j.val) : claim iso b H i j := by
    by_cases r : i.val < 10
    · exact a i j (by omega) r t
    by_cases r' : i.val < 21
    · exact c i j (by omega) r' t
    by_cases r'' : i.val < 35
    · exact d i j (by omega) r'' t
    exact e i j (by omega) i.isLt t
  intro i j
  rcases le_total i.val j.val with l|l
  · exact u i j l
  have h := u j i l
  unfold claim at h
  rwa [add_comm,add_comm (cross _ _ _ _)]

end Rate
end
end HP3D.Profile.Compact
