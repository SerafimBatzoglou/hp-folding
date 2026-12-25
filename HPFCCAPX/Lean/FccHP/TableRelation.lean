module

public import FccHP.TableRate

/-! Twelve tests per edge, at most four bit queries per test. The private
table uses all pairs, so the empty relation is also covered. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {A : Type} [Fintype A] [DecidableEq A]

variable {B : Type} [Fintype B] [DecidableEq B]

def rate (R : A × B → Bit) (f : Answers A) (g : Answers B) (p : Answers (A × B)) :=
  (total f + total g + total p + projection Prod.fst p f + projection Prod.snd p g +
    shift p R 1)/12

theorem rate_exact (R : A × B → Bit) (i : A) (j : B) (ok : R (i,j) = 1) :
    rate R (eval i) (eval j) (eval (i,j)) = 0 := by
  have k := shift_exact (i,j) R
  rw [ok] at k
  unfold rate
  rw [total_exact,total_exact,total_exact,projection_exact Prod.fst (i,j),
    projection_exact Prod.snd (i,j),k]
  norm_num

theorem sound (R : A × B → Bit) (d : A) (e : B) (f : Answers A)
    (g : Answers B) (p : Answers (A × B)) (h : rate R f g p < 1/768) :
    R (decode d f, decode e g) = 1 := by
  have a := total_nonneg f
  have b := total_nonneg g
  have c := total_nonneg p
  have u := projection_nonneg Prod.fst p f
  have v := projection_nonneg Prod.snd p g
  have w := shift_nonneg p R 1
  unfold rate at h
  have s : Pass f := of_total (by linarith)
  have t : Pass g := of_total (by linarith)
  have r : Pass p := of_total (by linarith)
  have i := projects Prod.fst (d,e) d r s (by linarith)
  have j := projects Prod.snd (d,e) e r t (by linarith)
  rw [← i,← j, Prod.mk.eta]
  exact shift_read (d,e) r (by linarith)

theorem penalty (R : A × B → Bit) (d : A) (e : B) (f : Answers A)
    (g : Answers B) (p : Answers (A × B)) :
    err (R (decode d f, decode e g)) 1 ≤ 768 * rate R f g p := by
  by_cases h : rate R f g p < 1/768
  · rw [sound R d e f g p h, show err 1 1 = 0 by simp [err]]
    unfold rate
    linarith [total_nonneg f,total_nonneg g,total_nonneg p,projection_nonneg Prod.fst p f,
      projection_nonneg Prod.snd p g,shift_nonneg p R 1]
  have : err (R (decode d f,decode e g)) 1 ≤ 1 := by unfold err; split <;> norm_num
  linarith

end FccHP.Table
