module

public import FccHP.NormalizeDistance

/-! Compare both the constraint loss and the designated input discrepancy with the regular graph loss. -/
@[expose] public section
namespace FccHP.Normalize
open Expander Mix Power
variable {V X I A : Type} {m n N r D : ℕ}

variable (S : Source V A m N)

theorem compare_ratio {a b k r u v : ℕ} (hu : 0 < u) (hv : 0 < v) (h : a ≤ k * b)
    (w : v ≤ r * u) : (a:ℚ) / u ≤ (↑(k*r) : ℚ) * (b / (v:ℚ)) := by
  rw [← mul_div_assoc,div_le_div_iff₀ (by exact_mod_cast hu) (by exact_mod_cast hv)]
  have t : a*v ≤ k*r*b*u := (Nat.mul_le_mul h w).trans_eq (by ring)
  exact_mod_cast t

def factor := 12 * (16*degree)

theorem card_tags_general (d : ℕ) : Fintype.card (Ports (Fin d)) = 16*d := by
  simp only [Ports,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  ring

theorem card_tags : Fintype.card Tags = 16*degree := card_tags_general _

theorem volume_aux {d : ℕ} (hd : 0 < d) (pos : 0 < N) (le : N ≤ m) :
    0 < count m N*d ∧ count m N*d ≤ (4*d)*m := by
  have h := size_count pos le
  exact ⟨Nat.mul_pos (by omega) hd, (Nat.mul_le_mul_right _ h.2).trans_eq (by ring)⟩

theorem rate_factor : 3*(4*Fintype.card Tags) = factor := by
  rw [card_tags,factor,← Nat.mul_assoc]

theorem volume (pos : 0 < N) (le : N ≤ m) :
    0 < Fintype.card (High m N) ∧ Fintype.card (High m N) ≤ (4*Fintype.card Tags)*m := by
  rw [Fintype.card_prod,Fintype.card_fin]
  exact volume_aux Fintype.card_pos pos le

variable [DecidableEq V] [DecidableEq A] [Fintype V] [Fintype A] (M : Menu A) (u : Copy m N → A)

theorem rate_cost (pos : 0 < N) (le : N ≤ m) :
    rate S.graph (project S M u) ≤ factor * rate (graph S) u := by
  obtain ⟨p,q⟩ := volume pos le
  have h := compare_ratio (pos.trans_le le) p (source_cost S M u (pos.trans_le le)) q
  rw [rate_factor] at h
  unfold rate
  rw [Fintype.card_fin]
  exact h

theorem marker_cost (pos : 0 < N) (le : N ≤ m) :
    diff (repeatBits m (bits S (project S M u))) (seen S u) ≤ factor * rate (graph S) u := by
  obtain ⟨p,q⟩ := volume pos le
  have h : m ≤ Fintype.card (Marker m N) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact (size_mark pos le).1
  have b : (edits (owner S) M u).card ≤ 3 * ((graph S).bad u).card :=
    (edit_cost S M u).trans (Nat.mul_le_mul_right _ (by decide))
  have d := compare_ratio ((pos.trans_le le).trans_le h) p ((seen_cost S M u).trans b)
    (q.trans (Nat.mul_le_mul_left _ h))
  rw [rate_factor] at d
  rw [diff_fraction]
  exact d

end FccHP.Normalize
