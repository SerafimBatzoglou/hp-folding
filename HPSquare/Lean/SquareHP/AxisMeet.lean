module

public import SquareHP.Four

/-! Two signed interval pairs always overlap up to the sum of their
    outer radii. Choose the two axes independently to get a common face. -/
@[expose] public section
namespace SquareHP.Quadrant

variable {p q z w d e : ℤ}

theorem axis_right (pos : 0 < d) (pos' : 0 < e) (wide : 400*d ≤ z) (wide' : 400*e ≤ w)
    (small : w ≤ z) (ratio : z ≤ 75*w) (le : p ≤ q) (close : q-p ≤ z+w-10*(d+e)) :
    ∃ b x, Inside true p z d x ∧ Inside b q w e x := by
  by_cases h : q+4*e ≤ p+z-10*d
  · refine ⟨true,max (p+4*d) (q+4*e),?_⟩
    simp only [Inside,oriented,↓reduceIte]
    omega
  · refine ⟨false,max (p+4*d) (q-w+10*e),?_⟩
    simp only [Inside,oriented,Bool.false_eq_true,↓reduceIte]
    omega

theorem Inside.reflect {x : ℤ} {b : Bool} (h : Inside b (-p) z d x) :
    Inside (!b) p z d (-x) := by
  cases b <;> simp [Inside,oriented] at h ⊢ <;> omega

theorem axis_meet (pos : 0 < d) (pos' : 0 < e) (wide : 400*d ≤ z) (wide' : 400*e ≤ w)
    (small : w ≤ z) (ratio : z ≤ 75*w) (close : max (p-q) (q-p) ≤ z+w-10*(d+e)) :
    ∃ a b x, Inside a p z d x ∧ Inside b q w e x := by
  rcases le_total p q with le|le
  · obtain ⟨b,x,u,v⟩ := axis_right pos pos' wide wide' small ratio le (by omega)
    exact ⟨true,b,x,u,v⟩
  · obtain ⟨b,x,u,v⟩ := axis_right pos pos' wide wide' small ratio (neg_le_neg le) (by omega)
    exact ⟨false,!b,-x,u.reflect,v.reflect⟩

end SquareHP.Quadrant

namespace SquareHP

def supDist (p q : Site) : ℤ :=
  max (max (p.1-q.1) (q.1-p.1)) (max (p.2-q.2) (q.2-p.2))

theorem supDist_comm (p q : Site) : supDist p q = supDist q p := by
  unfold supDist
  omega

theorem supDist_le (p q : Site) : supDist p q ≤ Box.dist p q := by
  unfold supDist Box.dist
  omega

namespace Quadrant.Four
variable {p q : Site} {z w d e : ℤ} {T U : Set Site}
  (A : Four T p z d) (B : Four U q w e)
include A B

theorem separate_small (pos : 0 < d) (pos' : 0 < e) (wide : 400*d ≤ z) (wide' : 400*e ≤ w)
    (small : w ≤ z) (ratio : z ≤ 75*w) (pair : Disjoint T U) :
    z+w-10*(d+e) < supDist p q := by
  by_contra! close
  obtain ⟨u,v,x,s,t⟩ := axis_meet pos pos' wide wide' small ratio (le_of_max_le_left close)
  obtain ⟨a,b,y,h,g⟩ := axis_meet pos pos' wide wide' small ratio (le_of_max_le_right close)
  exact Set.disjoint_left.mp pair (A (u,a) (x,y) ⟨s,h⟩) (B (v,b) (x,y) ⟨t,g⟩)

theorem separate (pos : 0 < d) (pos' : 0 < e) (wide : 400*d ≤ z) (wide' : 400*e ≤ w)
    (ratio : z ≤ 75*w) (ratio' : w ≤ 75*z) (pair : Disjoint T U) :
    z+w-10*(d+e) < supDist p q := by
  rcases le_total w z with le|le
  · exact A.separate_small B pos pos' wide wide' le ratio pair
  · rw [supDist_comm,add_comm z,add_comm d]
    exact B.separate_small A pos' pos wide' wide le ratio' pair.symm

end Quadrant.Four
end SquareHP
