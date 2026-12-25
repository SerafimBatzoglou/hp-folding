module

public import HP3D.CompactHalves

/-! Reserve part of a positive cubic term for higher-degree losses that share its three factors. An extra run-start factor costs at most half a unit. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

namespace Credits

def product (z : ℕ → ℝ) (l : List ℕ) := (l.map z).prod
def sum (z : ℕ → ℝ) (l : List Row) := (l.map (term z)).sum
def sorted (r : Row) : Row := (r.1,orderBy (fun a b => decide (a≤b)) r.2)

theorem sorted_term (z : ℕ → ℝ) (r : Row) : term z (sorted r)=term z r := by
  simp only [term,sorted]
  rw [((reorder _ _).map z).prod_eq]

theorem join (z : ℕ → ℝ) (l r : List Row) : sum z (l++r)=sum z l+sum z r :=
  by simp [sum]

abbrev Loss := ℕ × ℕ × List ℕ

def debit (l : List ℕ) (u : Loss) : Row := sorted (-(u.1:ℤ),l++u.2.1::u.2.2)
def valid (u : Loss) := decide (u.2.1=29 ∨ u.2.1=315)

variable {p : ArcId → ℝ} (h : Flow p)
include h

theorem unit (l : List ℕ) : product (col p) l ∈ Set.Icc (0:ℝ) 1 := by
  induction l with
  | nil => simp [product]
  | cons k l ih =>
    change col p k * product (col p) l ∈ Set.Icc (0:ℝ) 1
    exact ⟨mul_nonneg (h.unit k).1 ih.1,(mul_le_of_le_one_left ih.1 (h.unit k).2).trans ih.2⟩

theorem single (l : List ℕ) (u : Loss) (e : valid u) :
    -(u.1:ℝ)*product (col p) l ≤ 2*term (col p) (debit l u) := by
  have s : 2 * col p u.2.1 ≤ 1 := by
    rw [valid,decide_eq_true_eq] at e
    rcases e with a|a <;> rw [a]
    · exact h.separated.1
    exact h.separated.2
  have d := (mul_le_of_le_one_left (unit h u.2.2).1 s).trans (unit h u.2.2).2
  have b := mul_le_mul_of_nonneg_left d
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) u.1) (unit h l).1)
  rw [debit,sorted_term,term,Int.cast_neg,Int.cast_natCast,List.map_append,List.prod_append,
    List.map_cons,List.prod_cons]
  unfold product at b ⊢
  linarith only [b]

theorem several (l : List ℕ) (t : List Loss) (e : t.all valid) :
    -((t.map Prod.fst).sum:ℝ)*product (col p) l ≤ 2*sum (col p) (t.map (debit l)) := by
  induction t with
  | nil => simp [sum]
  | cons u t ih =>
    rw [List.all_cons,Bool.and_eq_true] at e
    have b := add_le_add (single h l u e.1) (ih e.2)
    simp only [sum,List.map_cons,List.sum_cons] at b ⊢
    rw [Nat.cast_add]
    linarith only [b]

structure Group where
  core : List ℕ
  price : ℕ
  losses : List Loss

namespace Group

def rows (a : Group) : List Row := (a.price,a.core) :: a.losses.map (debit a.core)
def reduced (a : Group) : Row := (2*(a.price:ℤ) - (a.losses.map Prod.fst).sum, a.core)
def check (a : Group) := a.losses.all valid && decide (0≤a.reduced.1)

theorem bound (a : Group) (e : a.check) :
    term (col p) a.reduced ≤ 2 * sum (col p) a.rows := by
  have u := several h a.core a.losses (Bool.and_eq_true_iff.mp e).1
  simp only [reduced,rows,term,sum,List.map_cons,List.sum_cons,product] at u ⊢
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  linarith only [u]

end Group

theorem reserve (g : List Group) (e : g.all Group.check) :
    sum (col p) (g.map Group.reduced) ≤ 2 * sum (col p) (g.flatMap Group.rows) := by
  induction g with
  | nil => simp [sum]
  | cons a g ih =>
    rw [List.all_cons,Bool.and_eq_true] at e
    rw [List.flatMap_cons,join,mul_add]
    exact add_le_add (Group.bound h a e.1) (ih e.2)

end Credits

end
end HP3D.Profile.Compact
