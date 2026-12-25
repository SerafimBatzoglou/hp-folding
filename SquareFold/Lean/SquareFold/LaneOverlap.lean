module

public import SquareFold.LaneLast

/-! Three-block projections. When two demands for the middle color
cannot be made disjoint, the overlap occurs between both outside
blocks. The lists here are subsequences in the original order. -/
@[expose] public section
namespace SquareFold.Lane
open List Projection
variable {s u v : List Bool} {p q l r a b i j : ℕ}

theorem shared (color : Bool)
    (left : (u ++ replicate p color).Sublist s)
    (right : (replicate q color ++ v).Sublist s)
    (pos : s.count color < p+q) :
    (u ++ replicate (p+q-s.count color) color ++ v).Sublist s := by
  obtain ⟨x,h,eq,hx,hp⟩ := append_sublist_iff.mp left
  obtain ⟨w,z,eq',hq,hz⟩ := append_sublist_iff.mp right
  rw [replicate_sublist_iff] at hp hq
  rw [eq,count_append] at pos ⊢
  rcases append_eq_append_iff.mp (eq.symm.trans eq') with ⟨y,e,g⟩|⟨y,e,g⟩
  · rw [e,count_append] at hq
    rw [g,count_append] at hp ⊢
    rw [← append_assoc]
    exact (hx.append (replicate_sublist_iff.mpr (by omega))).append hz
  rw [e,count_append] at pos
  omega

def forward (s : List Bool) (j r : ℕ) :=
  (Projection.ones j ++ zeros r).Sublist s
def backward (s : List Bool) (l i : ℕ) :=
  (zeros l ++ Projection.ones i).Sublist s

theorem forward_start (s : List Bool) : forward s 0 (s.count false) := by
  simp [forward,Projection.ones,zeros,replicate_sublist_iff]

theorem backward_start (s : List Bool) : backward s 0 (s.count true) := by
  simp [backward,Projection.ones,zeros,replicate_sublist_iff]

theorem next_forward (ha : a = s.count false) (hb : b = s.count true)
    (h : ¬backward s l i) (ar : l+r = a+1) (bj : i+j = b+1)
    (hl : 1 ≤ l) (hi : 1 ≤ i) : forward s j r := by
  by_cases hr : r = 0
  · simp only [forward,hr,zeros,replicate_zero,append_nil,Projection.ones,
      replicate_sublist_iff]
    omega
  by_cases hj : j = 0
  · simp only [forward,hj,Projection.ones,replicate_zero,nil_append,zeros,
      replicate_sublist_iff]
    omega
  have q := (Circle.blocks s a b l i ha hb hl (by omega) hi (by omega)).resolve_left h
  rw [show b-i+1 = j by omega,show a-l+1 = r by omega] at q
  exact q

theorem sharedZeros (ha : a = s.count false) (f : forward s j r) (g : backward s l i)
    (size : a < r+l) :
    (Projection.ones j ++ zeros (r+l-a) ++ Projection.ones i).Sublist s := by
  subst a
  exact shared false f g size

theorem sharedOnes (hb : b = s.count true) (f : forward s j r) (g : backward s l i)
    (size : b < i+j) :
    (zeros l ++ Projection.ones (i+j-b) ++ zeros r).Sublist s := by
  subst b
  exact shared true g f size

end SquareFold.Lane
