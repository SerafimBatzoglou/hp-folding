module

public import HP3D.CompactSlots

/-! Charge each higher-degree loss at a certified upper bound on the unmatched rate. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Reprice
open Credits

def residual (a : ℕ) (g : Group) : Row :=
  (500*(g.price:ℤ) - a*(g.losses.map Prod.fst).sum,g.core)

def inflate (r : Row) : Row := (500*r.1,r.2)

def savingsAt (a : ℕ) := buckets.map (residual a) ++ spare.map inflate

theorem inflated (z : ℕ → ℝ) (l : List Row) :
    sum z (l.map inflate) = 500*sum z l := by
  induction l with
  | nil => simp [sum]
  | cons r l ih =>
    simp only [List.map_cons,sum,List.sum_cons] at ih ⊢
    rw [ih,term,term,inflate,Int.cast_mul,Int.cast_ofNat]
    ring

variable {p : ArcId → ℝ} (h : Flow p) {a : ℕ} (cap : 500*col p 1 ≤ a)
include h cap

theorem one (l : List ℕ) (u : Loss) (e : valid u) :
    -((a:ℝ)*u.1)*product (col p) l ≤ 500*term (col p) (debit l u) := by
  have s : 500 * col p u.2.1 ≤ (a:ℝ) := by
    rw [valid,decide_eq_true_eq] at e
    obtain ⟨n,m,_⟩ := Run.identities h
    rcases e with b|b <;> rw [b]
    · linarith only [cap,n,(h.unit 26).1]
    linarith only [cap,m,(h.unit 312).1]
  have d := (mul_le_mul_of_nonneg_right s (unit h u.2.2).1).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (unit h u.2.2).2)
  have b := mul_le_mul_of_nonneg_left d
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) u.1) (unit h l).1)
  rw [debit,sorted_term,term,Int.cast_neg,Int.cast_natCast,List.map_append,List.prod_append,
    List.map_cons,List.prod_cons]
  unfold product at b ⊢
  linarith only [b]

theorem total (l : List ℕ) (t : List Loss) (e : t.all valid) :
    -((a:ℝ)*(t.map Prod.fst).sum)*product (col p) l ≤ 500*sum (col p) (t.map (debit l)) := by
  induction t with
  | nil => simp [sum]
  | cons u t ih =>
    rw [List.all_cons,Bool.and_eq_true] at e
    have b := add_le_add (one h cap l u e.1) (ih e.2)
    simp only [sum,List.map_cons,List.sum_cons] at b ⊢
    rw [Nat.cast_add]
    linarith only [b]

theorem group (g : Group) (e : g.check) :
    term (col p) (residual a g) ≤ 500 * sum (col p) g.rows := by
  have t := total h cap g.core g.losses (Bool.and_eq_true_iff.mp e).1
  simp only [residual,Group.rows,term,sum,List.map_cons,List.sum_cons,product] at t ⊢
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  linarith only [t]

theorem all (g : List Group) (e : g.all Group.check) :
    sum (col p) (g.map (residual a)) ≤ 500 * sum (col p) (g.flatMap Group.rows) := by
  induction g with
  | nil => simp [sum]
  | cons b g ih =>
    rw [List.all_cons,Bool.and_eq_true] at e
    rw [List.flatMap_cons,Credits.join,mul_add]
    exact add_le_add (group h cap b e.1) (ih e.2)

theorem lower :
    7/2 + col p 2 - (9*col p 1 - Run.discount (col p)) * (col p 2 + col p 4) +
      sum (col p) (savingsAt a) / 4000 ≤ score (col p) := by
  rw [score,original,rebuilt,Credits.join,Credits.join,loss_eq,savingsAt,Credits.join,inflated]
  linarith only [all h cap buckets checked.2.1,Run.upper h]

theorem part (f : Row → Bool) (pos : (savingsAt a).all fun r => decide (0≤r.1)) :
    7/2 + col p 2 - (9*col p 1 - Run.discount (col p)) * (col p 2 + col p 4) +
      sum (col p) ((savingsAt a).filter f) / 4000 ≤ score (col p) := by
  apply le_trans _ (lower h cap)
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by norm_num)
  suffices ∀ l : List Row, (l.all fun r => decide (0≤r.1)) →
      sum (col p) (l.filter f) ≤ sum (col p) l from this _ pos
  intro l
  induction l with
  | nil => intro; exact le_rfl
  | cons r l ih =>
    intro e
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at e
    have b : 0 ≤ term (col p) r := mul_nonneg (by exact_mod_cast e.1) (unit h _).1
    rw [List.filter_cons]
    split
    · exact add_le_add le_rfl (ih e.2)
    exact le_add_of_nonneg_of_le b (ih e.2)

end Reprice

end
end HP3D.Profile.Compact
