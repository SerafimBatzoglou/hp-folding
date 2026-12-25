module

public import SquareFold.HeadBridge

/-! Work in the row carrying the new center or the new partner.
A wrap leaves at least the five steps contributed by the padding. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units Match

def drift (n head last next : ℤ) := next-last + if head < next then 0 else n

theorem same_entries {x y : Offer} (n : ℤ) (e : x.centerLeft = y.centerLeft) :
    entryX n x y = drift n x.center x.center y.center ∧
    entryY n x y = drift n (front x) x.tip (front y) := by
  have g : front x = x.tip - width x := rfl
  cases a : y.centerLeft <;>
    simp only [entryX,entryY,e,a,advance,lap,left,right,drift,↓reduceIte,Bool.false_eq_true] <;>
    split_ifs <;> constructor <;> omega

theorem switched_entries {x y : Offer} (n : ℤ) (e : x.centerLeft ≠ y.centerLeft) :
    entryX n x y = drift n (front x) x.tip y.center ∧
    entryY n x y = drift n x.center x.center (front y) := by
  have g : front x = x.tip - width x := rfl
  cases a : y.centerLeft <;> cases b : x.centerLeft <;>
    simp only [a,b,ne_eq,Bool.false_eq_true,Bool.true_eq_false,not_true_eq_false] at e
  all_goals
    simp only [entryX,entryY,a,b,advance,lap,left,right,drift,↓reduceIte,
      Bool.false_eq_true,Bool.true_eq_false]
    split_ifs <;> constructor <;> omega

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {x y : ℤ}

theorem wrap_length (i : x ∈ X rev A) (j : y ∈ X rev B) : 5 ≤ y-x+Sites.period w := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp j
  have := a.isLt
  have := b.isLt
  cases rev <;> simp [coord,Sites.period] <;> omega

theorem drift_bound {z v : ℤ} (i : x ∈ X rev A) (j : y ∈ X rev B) (u : v ≤ 5)
    (p : z < y → v ≤ y-x) : v ≤ drift (Sites.period w) z x y := by
  unfold drift
  have := wrap_length i j
  split <;> omega

theorem drift_parity (w : Word) (z x y : ℤ) :
    drift (Sites.period w) z x y % 2 = (y-x)%2 := by
  have e : Sites.period w % 2 = 0 := by unfold Sites.period; omega
  unfold drift
  split <;> omega

theorem center_entry (s : Sides A B) (i : x ∈ X rev (centers A)) (j : y ∈ X rev (centers A)) :
    drift (Sites.period w) x x y % 2 = 0 ∧ 4 ≤ drift (Sites.period w) x x y := by
  refine ⟨?_,drift_bound i j (by omega) (fun l => by have := s.spaced _ _ i _ j l; omega)⟩
  rw [drift_parity]
  obtain ⟨_,t,_⟩ := s
  obtain ⟨p,a,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨q,b,rfl⟩ := Finset.mem_image.mp j
  have e := (mem_side.mp (t (center_sub A a))).2.trans (mem_side.mp (t (center_sub A b))).2.symm
  have eq : p.val % 2 = q.val % 2 := by
    by_cases u : p.val % 2 = 0 <;> by_cases v : q.val % 2 = 0 <;>
      simp [evenIdx,u,v] at e <;> omega
  cases rev <;> simp [coord] <;> omega

end SquareFold.Alignment
