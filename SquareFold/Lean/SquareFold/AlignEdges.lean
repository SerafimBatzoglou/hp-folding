module

public import SquareFold.AlignLists

/-! Count incidences between a fixed center and the sites of a
partner unit. In opposite signed coordinates adjacency means
that the two coordinates add to one or negative one. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units

def bond (x y : ℤ) : ℤ := if x+y=1 ∨ x+y= -1 then 1 else 0

def incidence (x y : ℤ) (s : Bool) := bond x y + if s then 0 else bond x (y-2)

theorem incidence_nonneg (x y : ℤ) (s : Bool) : 0 ≤ incidence x y s := by
  unfold incidence bond
  split_ifs <;> omega

theorem sum_tips (x : ℤ) (s : Finset ℤ) :
    ∑ y ∈ tips s, incidence x y (single s y) = ∑ y ∈ s, bond x y := by
  have e (y : ℤ) :
      incidence x y (single s y) = bond x y + if y-2 ∈ pairs s then bond x (y-2) else 0 := by
    by_cases h : y-2 ∈ pairs s <;> simp [incidence,single,h]
  have p : pairs s ⊆ s := fun _ h => start h
  simp_rw [e]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_sdiff (f := bond x) p]
  apply congrArg (fun z => (∑ y ∈ tips s, bond x y)+z)
  apply Finset.sum_bij (fun y _ => y-2)
  · exact fun _ h => (Finset.mem_filter.mp h).2
  · intro a _ b _ h
    omega
  · intro y h
    exact ⟨y+2,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨finish h,apart h⟩,
      by rw [show y+2-2=y by omega]; exact h⟩,by omega⟩
  exact fun _ _ => rfl

variable {w : Word}

theorem bond_iff (rev : Bool) (i j : Idx w) :
    bond (coord rev i) (coord (!rev) j) = if Along i j then 1 else 0 := by
  have e : coord rev i + coord (!rev) j = 1 ∨ coord rev i + coord (!rev) j = -1 ↔ Along i j := by
    cases rev <;> simp only [Along,coord,Bool.not_false,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte] <;> omega
  simp only [bond,e]

theorem all_edges (rev : Bool) (A B : Finset (Idx w)) :
    ∑ x ∈ X rev A, ∑ y ∈ tips (X (!rev) B), incidence x y (single (X (!rev) B) y) =
      ((edges A B).card:ℤ) := by
  simp_rw [sum_tips]
  rw [edges,← Finset.sum_boole,Finset.sum_product,X,
    Finset.sum_image (coord_inj rev).injOn]
  apply Finset.sum_congr rfl
  intro i _
  rw [X,Finset.sum_image (coord_inj (!rev)).injOn]
  exact Finset.sum_congr rfl fun j _ => bond_iff _ _ _

end SquareFold.Alignment
