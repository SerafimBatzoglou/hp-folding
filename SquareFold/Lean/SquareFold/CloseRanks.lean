module

public import SquareFold.CloseThreeRows

/-! Retain only rank pairs at which the two- and three-block
comparisons could still fail for the specified lower bounds. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
variable {x y z l m r i j a c d : ℕ}

def twoOK (x y l r : ℕ) : Bool :=
  decide (min l (x+y) ≤ 12 ∧ min r (x+y) ≤ 12 ∧
    min x l + min y r ≤ 12 ∧ min x r + min y l ≤ 12)

def threeOK (x y z i j : ℕ) : Bool :=
  let m := j-i
  let r := 16-j
  decide (0 < i ∧ i < j ∧ j < 16) &&
    twoOK x y i (m+r) && twoOK y z m (r+i) && twoOK z x r (i+m) &&
    decide (min x r + min i z + min y m ≤ 12 ∧
      min i x + min y r + min m z ≤ 12 ∧ min y i + min m x + min z r ≤ 12)

theorem two_ok (p : TestPair 12 x y l r) (h : a ≤ x) (k : c ≤ y) :
    twoOK a c l r = true := by
  obtain ⟨_,_,s,t,u,v⟩ := p.lower h k
  exact decide_eq_true ⟨s,t,u,v⟩

theorem TestThree.ok (p : TestThree 12 x y z i (j-i) (16-j))
    (lo : 0 < i) (mid : i < j) (hi : j < 16) (h : a ≤ x) (k : c ≤ y) (f : d ≤ z) :
    threeOK a c d i j = true := by
  unfold threeOK
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨lo,mid,hi⟩,two_ok p.xy h k⟩,two_ok p.yz k f⟩,two_ok p.zx f h⟩,?_,?_,?_⟩
  · exact le_trans (add_le_add (add_le_add (min_le_min h le_rfl)
      (min_le_min le_rfl f)) (min_le_min k le_rfl)) p.first
  · exact le_trans (add_le_add (add_le_add (min_le_min le_rfl h)
      (min_le_min k le_rfl)) (min_le_min le_rfl f)) p.second
  exact le_trans (add_le_add (add_le_add (min_le_min k le_rfl)
    (min_le_min le_rfl h)) (min_le_min f le_rfl)) p.third

def covers (a c d : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (List.range 16).all fun i => (List.range 16).all fun j =>
    !(threeOK a c d i j) || L.contains (i,j)

theorem covered {L : List (ℕ × ℕ)} (cover : covers a c d L = true) (mid : i < j) (hi : j < 16)
    (p : threeOK a c d i j = true) : (i,j) ∈ L := by
  have := List.all_eq_true.mp (List.all_eq_true.mp cover i (List.mem_range.mpr (mid.trans hi)))
    j (List.mem_range.mpr hi)
  simpa [p] using this

end SquareFold.Swing.Arcs
