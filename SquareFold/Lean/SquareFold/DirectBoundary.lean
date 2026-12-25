module

public import SquareFold.DirectScore
public import SquareFold.Direct64L
public import SquareFold.Direct64R
public import SquareFold.Direct61
public import SquareFold.PairedBridge

/-! Both assignments of the parity names are covered. -/
@[expose] public section
namespace SquareFold.Middle.Direct
open SquareHP SquareFold.Units

theorem final_two {i : Fin 292} (h : i = 0 ∨ i = 1) : outside i = true := by
  rcases h with rfl|rfl
  · exact Bool.and_eq_true_iff.mpr ⟨side61,side61⟩
  exact Bool.and_eq_true_iff.mpr ⟨side64L,side64R⟩

theorem chosen {w : Word} {i : Fin 292} {N L : ℤ} {test : Filters.Test}
    (fit : (entry i).1 ≤ cap w) (pop : Populations w (entry i).1 N L)
    (h : i = 0 ∨ i = 1) (ok : both test i = true) :
    outer (((entry i).1-1:ℕ)/2:ℕ) N L (entry i).2 = true ∧
    inside test (((entry i).1-1:ℕ)/2:ℕ) N L (entry i).2 = true := by
  have out := final_two h
  have bounds := entry_bounds i
  have sizes' := sizes fit
  simp only [Populations,sizes'.1,sizes'.2] at pop
  have cast : (↑(((entry i).1-1)/2:ℕ) : ℤ) = ((entry i).1-1:ℤ)/2 := by omega
  have cast' : (↑((entry i).1/2:ℕ) : ℤ) = ((entry i).1:ℤ)/2 := by omega
  simp only [outside,both,Bool.and_eq_true] at out ok
  rcases pop with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [cast,cast']
    exact ⟨out.1,ok.1⟩
  rw [cast,cast']
  exact ⟨out.2,ok.2⟩

end SquareFold.Middle.Direct
