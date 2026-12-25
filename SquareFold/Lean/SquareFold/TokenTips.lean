module

public import SquareFold.SwitchDirected
public import SquareFold.Centers

/-! A partner token is located at its last site in the row.
Recover its size and first site from that location. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareFold.Units

def tips (s : Finset ℤ) := s \ pairs s

def single (s : Finset ℤ) (y : ℤ) := decide (y-2 ∉ pairs s)

def first (s : Finset ℤ) (y : ℤ) := if single s y then y else y-2

variable {s : Finset ℤ} {a y : ℤ}

theorem tip_count (s : Finset ℤ) : (tips s).card = count s := by
  rw [tips,Finset.card_sdiff_of_subset (fun _ h => start h)]
  rfl

theorem tip_first (h : y ∈ tips s) :
    first s y ∈ heads s ∧ tip s (first s y) = y ∧
      mass (single s) y = (Units.mass s (first s y) : ℤ) := by
  obtain ⟨i,j⟩ := Finset.mem_sdiff.mp h
  by_cases e : y-2 ∈ pairs s
  · have v : single s y = false := decide_eq_false (by exact not_not.mpr e)
    rw [first,v,ite_eq_right (by decide)]
    refine ⟨pair_head e,?_,?_⟩
    · rw [tip,ite_eq_left e,sub_add_cancel]
    rw [mass,v,Units.mass,ite_eq_left e]
    rfl
  have v : single s y = true := decide_eq_true e
  rw [first,v,ite_eq_left rfl]
  refine ⟨Finset.mem_filter.mpr ⟨i,e⟩,?_,?_⟩
  · rw [tip,ite_eq_right j]
  rw [mass,v,Units.mass,ite_eq_right j]
  rfl

theorem first_tip (h : a ∈ heads s) : tip s a ∈ tips s ∧ first s (tip s a) = a := by
  by_cases p : a ∈ pairs s
  · rw [tip,ite_eq_left p]
    exact ⟨Finset.mem_sdiff.mpr ⟨finish p,apart p⟩,
      by simp [first,single,p]⟩
  rw [tip,ite_eq_right p]
  exact ⟨Finset.mem_sdiff.mpr ⟨head_mem h,p⟩,
    by simp [first,single,(Finset.mem_filter.mp h).2]⟩

theorem tip_mass (s : Finset ℤ) :
    ∑ y ∈ tips s, mass (single s) y = (s.card:ℤ) := by
  rw [← sum_mass s,Nat.cast_sum]
  apply Finset.sum_bij (fun y _ => first s y)
  · exact fun y i => (tip_first i).1
  · intro u i v j e
    exact (tip_first i).2.1.symm.trans ((congrArg (tip s) e).trans (tip_first j).2.1)
  · exact fun a i => ⟨_,(first_tip i).1,(first_tip i).2⟩
  exact fun y i => (tip_first i).2.2

end SquareFold.Alignment
