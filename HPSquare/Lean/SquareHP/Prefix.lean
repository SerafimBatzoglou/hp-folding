module

public import SquareHP.Dual

/-! Face values for any initial part of the actual fold. The signed crossing
    number is an integer. An auxiliary total position map is only evaluated
    at valid indices when measuring a prefix ending at a word index. -/
@[expose] public section
namespace SquareHP
open Flux

namespace Fold
variable {w : Word} (f : Fold w)

def atTime (k : ℕ) : Site := if h : k < w.length then f.pos ⟨k,h⟩ else 0

@[simp] theorem at_index (i : Idx w) : f.atTime i.val = f.pos i := by
  simp [atTime,i.isLt]

theorem step_time {k : ℕ} (h : k+1 < w.length) : Adj (f.atTime k) (f.atTime (k+1)) := by
  have u : k < w.length := by omega
  simp only [atTime,dite_eq_left u,dite_eq_left h]
  exact f.step _ _ rfl

def paint (k : ℕ) (z : Site) :=
  ∑ i ∈ Finset.range k, edge (f.atTime i) (f.atTime (i+1)) z

def flow (k : ℕ) (x y : Site) :=
  ∑ i ∈ Finset.range k, toll (f.atTime i) (f.atTime (i+1)) x y

theorem jump_paint {k : ℕ} (h : k < w.length) {x y : Site} (test : Adj x y) :
    jump (f.paint k) x y =
      f.flow k x y + charge x y (f.atTime 0) - charge x y (f.atTime k) := by
  induction k with
  | zero => simp [jump,paint,flow]
  | succ k ih =>
    have a := ih (by omega)
    have b := jump_edge (f.step_time h) test
    unfold jump paint flow at a ⊢
    unfold jump at b
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    omega

theorem flow_symm (k : ℕ) (x y : Site) : f.flow k y x = -f.flow k x y := by
  simp only [flow,toll_symm _ _ x y, Finset.sum_neg_distrib]

theorem time_unique {i j : ℕ} (hi : i < w.length) (hj : j < w.length) :
    f.atTime i = f.atTime j ↔ i = j := by
  simp only [atTime,dite_eq_left hi,dite_eq_left hj,f.unique.eq_iff,Fin.mk.injEq]

theorem flow_forward (k i j : Idx w) (a : i.val+1 = j.val) :
    f.flow k.val (f.pos i) (f.pos j) = if i.val < k.val then 1 else 0 := by
  have e (n : ℕ) (hn : n ∈ Finset.range k.val) :
      toll (f.atTime n) (f.atTime (n+1)) (f.pos i) (f.pos j) = if n = i.val then 1 else 0 := by
    have h := Finset.mem_range.mp hn
    have lt : n+1 < w.length := by omega
    have u : n < w.length := by omega
    rw [← f.at_index i,← f.at_index j]
    simp only [toll,f.time_unique u i.isLt,f.time_unique lt j.isLt,
      f.time_unique lt i.isLt,f.time_unique u j.isLt]
    split_ifs <;> omega
  rw [flow,Finset.sum_congr rfl e]
  rw [← Finset.sum_filter]
  by_cases h : i.val < k.val
  · have single : (Finset.range k.val).filter (· = i.val) = {i.val} := by ext; simp; grind
    rw [single, Finset.sum_singleton, ite_eq_left h]
  · have nil : (Finset.range k.val).filter (· = i.val) = ∅ := by ext; simp; grind
    rw [nil, Finset.sum_empty, ite_eq_right h]

def FreeEdge (i : Idx w) (z : Site) := ∀ j, Along i j → f.pos j ≠ z

theorem flow_free (k i : Idx w) {z : Site} (free : f.FreeEdge i z) :
    f.flow k.val (f.pos i) z = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  have h := Finset.mem_range.mp hn
  let a : Idx w := ⟨n,by omega⟩
  let b : Idx w := ⟨n+1,by omega⟩
  have succ : a.val+1 = b.val := rfl
  have ne₁ : ¬(f.pos a = f.pos i ∧ f.pos b = z) := by
    rintro ⟨e,t⟩
    obtain rfl := f.unique e
    exact free _ (.inl succ) t
  have ne₂ : ¬(f.pos b = f.pos i ∧ f.pos a = z) := by
    rintro ⟨e,t⟩
    obtain rfl := f.unique e
    exact free _ (.inr succ) t
  change toll (f.atTime a.val) (f.atTime b.val) _ _ = _
  rw [f.at_index,f.at_index,toll,ite_eq_right ne₁,ite_eq_right ne₂]
  rfl

theorem mate_free {i j : Idx w} (h : j ∈ f.mates i) : f.FreeEdge i (f.pos j) := by
  intro k hk e
  exact (f.mem_mates.mp h).2.1 (f.unique e ▸ hk)

end Fold
end SquareHP
