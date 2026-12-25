module

public import HP3D.StripCut

/-! State what the row catalogue must prove on contiguous intervals of a paid list, including the last unused bridge at a cut. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
namespace Ticket

def SideCost (D : ℕ) (u : Book) (z : ℤ) :=
  ∃ a e k A, read u = a++e ∧ Face a z (levels u) k A ∧
    k ≤ D*u.length ∧ income u ≤ mass z (levels u) A + D

structure Supply (D : ℕ) (l : Book) : Prop where
  bounded : ∀ t ∈ l, t.amount ≤ D
  sectionCost : ∀ p u q : Book, l = p++u++q → u≠[] → ∀ z, SideCost D u z

variable {p a w b q : Book} {x y t : Gaps} {N D : ℕ}

theorem budget_bound (e : t = x++read (p++(a++w++b)++q)++y)
    (hp : p.length=66) (size : D ≤ N) :
    D*a.length + D*b.length + 13 ≤ budget N t := by
  have h := (bounds (p++(a++w++b)++q)).1
  simp only [List.length_append,hp] at h
  have m : a.length+b.length+13 ≤ t.length := by
    rw [e,List.length_append,List.length_append]; omega
  have := Nat.mul_le_mul size (show a.length+b.length ≤ t.length by omega)
  rw [Nat.mul_add] at this
  rw [budget,Nat.add_mul,one_mul]
  omega

theorem trim {u v f g : Gaps}
    (e : t = x++read (p++(a++w++b)++q)++y) (hp : p.length=66)
    (hq : q.length=67) (hw : w.length=5) (i : read a = u++f) (j : read b=v++g) :
    ∃ s c d : Gaps, ∃ r : ℕ, t = s++(u++c++v)++d++[r] ∧
      5 ≤ c.length ∧ 66 ≤ s.length ∧ 66 ≤ d.length := by
  have h : 67 ≤ (g++read q++y).length := by
    have := bounds q
    rw [List.length_append,List.length_append]; omega
  rcases List.eq_nil_or_concat (g++read q++y) with a'|⟨d,r,o⟩
  · rw [a',List.length_nil] at h; omega
  rw [List.concat_eq_append] at o
  refine ⟨x++read p,f++read w,d,r,?_,?_,?_,?_⟩
  · rw [List.append_assoc _ d,← o,e]
    simp only [read_append,i,j,List.append_assoc]
  · have := bounds w
    rw [List.length_append]; omega
  · have := bounds p
    rw [List.length_append]; omega
  rw [o,List.length_append,List.length_singleton] at h; omega

end Ticket
end

end HP3D.Profile.Runs.Strip
