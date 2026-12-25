module

public import CubicHP.ExtraSpec
public import CubicHP.ExtraStart

/-! Select the last short primary gap, or the all-long row.
Height two has a separate test of the first secondary spacing. -/
@[expose] public section
namespace CubicHP.Ratio.Elastic.Extra
open LocalPlan

def scan (q : ℕ) (u : Clock) : ℕ → ℕ
  | 0 => 0
  | m+1 => if m+1 < q ∧ u (m+1) = u m+2 then m+1 else scan q u m

def index (q : ℕ) (u v : Clock) :=
  let s := scan q u 27
  if q = 2 ∧ s = 0 ∧ v 2 = v 1+2 then 2 else s

def times (q d : ℕ) (u v : Clock) (i : ℕ) :=
  if i = 0 then 0 else if i ≤ q then u (i-1)
  else if i < 2*q+3 then v (i-q) else d

variable {q k m i d : ℕ} {u v : Clock} {H : ℕ → Prop}

theorem scanned (q : ℕ) (u : Clock) (m : ℕ) :
    (scan q u m = 0 ∧ ∀ i < m, i+1 < q → u (i+1) ≠ u i+2) ∨
    (0 < scan q u m ∧ scan q u m < q ∧ u (scan q u m) = u (scan q u m-1)+2) := by
  induction m with
  | zero => simp [scan]
  | succ m ih =>
    rw [scan]
    split
    · rename_i h
      exact .inr ⟨by omega,h.1,h.2⟩
    rcases ih with ⟨e,r⟩|h
    · left
      refine ⟨e,fun i l b => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|lt
      · exact fun a => by omega
      exact r i lt b
    exact .inr h

structure Long (H : ℕ → Prop) (q d : ℕ) (u v : Clock) : Prop where
  p : Samples H d q (q+3) u v
  low : 2 ≤ q
  high : q ≤ 28
  first : u 0 = 2
  last : v (q+2)+5 ≤ d

namespace Long
variable (a : Long H q d u v)
include a

theorem bound : index q u v < count q := by
  have := scanned q u 27
  have := a.low
  simp only [count,index]
  split_ifs <;> omega

theorem primary (l : i < q-1) : Span H (u i) (u (i+1)) (early (index q u v) i) := by
  obtain ⟨_,b,h⟩ := a.p.early i (by omega)
  have := (a.p.early (i+1) (by omega)).2.1
  have := a.p.left i (i+1) (by omega) (by omega)
  have small := a.high
  have w : index q u v = 0 → u (i+1) ≠ u i + 2 := by
    simp only [index]
    split
    · omega
    intro e
    exact ((scanned q u 27).resolve_right (by omega)).2 i (by omega) (by omega)
  have fixed : index q u v = i+1 → u (i+1) = u i+2 := by
    simp only [index]
    split
    · omega
    intro e
    have x := ((scanned q u 27).resolve_left (by omega)).2.2
    rwa [e,Nat.add_sub_cancel] at x
  unfold early
  split_ifs <;> unfold Span <;> simp only [h,true_and,one_mul,zero_mul] <;> omega

theorem secondary (l : i < q+1) :
    Span H (v (i+1)) (v (i+2)) (late q (index q u v) i) := by
  obtain ⟨_,b,h⟩ := a.p.late (i+1) (by omega)
  have := (a.p.late (i+2) (by omega)).2.1
  have := a.p.right (i+1) (i+2) (by omega) (by omega)
  by_cases t : q = 2 ∧ i = 0
  · obtain ⟨rfl,rfl⟩ := t
    have := scanned 2 u 27
    simp only [Nat.zero_add] at *
    simp only [late,index,ite_true,and_self,true_and]
    split_ifs <;> unfold Span <;> simp only [h,true_and,one_mul,zero_mul] <;> omega
  rw [late,ite_eq_right t]
  refine ⟨h,by omega,?_⟩
  simp only [one_mul]; omega

end Long
end CubicHP.Ratio.Elastic.Extra
