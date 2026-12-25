module

public import HP3D.CompactRateResidual

/-! Recover the shifted individual prices from integer graph tests. -/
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
abbrev Grid := ℕ → Raw

def fees (E : Grid) (r : Fin 67) : Kernel := fun i j => (E i r.val j:ℝ)/10000000000000

def ask (iso : Bool) (q : ℕ → ℝ) (E : Grid) : Offers :=
  fun r i => contract (10+routes iso) q (fees E r i)

def charge (k n a : ℕ) (iso : Bool) (X : ℕ → Dual.Form) (L : Rows) (E : Grid)
    (i r : ℕ) :=
  (AuditRow.dot k n (L i) (rem iso r) 15).minus
    (AuditRow.scale (2*entry r 0*a) (AuditRow.dot k n X (E i r) (10+routes iso)))

def tests (k n a : ℕ) (iso : Bool) (X : ℕ → Dual.Form) (L : Rows) (E : Grid)
    (d : Vector.Matrix) (u : ℕ → Dual.Form) (w : ℕ → ℕ → Ticket) :=
  ∀ i : Fin 10, ∀ r : Fin 67, AuditRow.test k n 670 d u (w i.val r.val)
    (charge k n a iso X L E i.val r.val) = true

theorem linear {k n a t : ℕ} {iso : Bool} {X : ℕ → Dual.Form} {L : Rows} {E : Grid}
    {d : Vector.Matrix} {u : ℕ → Dual.Form} {w : ℕ → ℕ → Ticket} {z q : ℕ → ℝ}
    (ok : tests k n a iso X L E d u w) (a0 : 0 < a) (t0 : 0 < t)
    (h : AuditRow.Ready z 670 d u)
    (e : ∀ j < 10+routes iso, Dual.amount z (X j) = t*q j) :
    Individual (routes iso) (mapping iso) (basis iso) (realize (t*10*a) L z) (ask iso q E) := by
  intro i hi r
  let den := ((↑(t*10*a):ℝ)*1000000000000)
  have pos : 0 < den := by unfold den; positivity
  have v (j : ℕ) (_ : j < 15) : Dual.amount z (L i j) = den * realize (t*10*a) L z i j :=
    (mul_div_cancel₀ _ pos.ne').symm
  have b (j : ℕ) (_ : j < 10+routes iso) :
      (E i r.val j:ℝ) = 10000000000000 * fees E r i j :=
    (mul_div_cancel₀ _ (by norm_num : (10000000000000:ℝ) ≠ 0)).symm
  have y := (dot_valid (k:=k) (n:=n) v (fun j _ => rem_real iso r j)).sub
    ((dot_valid e b).mul (2*entry r.val 0*a))
  have f := AuditRow.transfer h y (ok ⟨i,hi⟩ r)
  have flip (x y : ℕ → ℝ) : contract 15 x y = contract 15 y x :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [flip] at f
  apply le_of_mul_le_mul_left _ (mul_pos pos (mul_pos (count_pos r) (by norm_num : (0:ℝ) < 2)))
  apply le_trans _ (sub_nonneg.mp f)
  unfold den ask Scan.count
  push_cast
  exact le_of_eq (by ring)

end Rate
end
end HP3D.Profile.Compact
