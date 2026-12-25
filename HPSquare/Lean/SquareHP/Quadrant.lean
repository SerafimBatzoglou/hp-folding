module

public import SquareHP.Attachment

/-! Assign a sign pair to a near-square by testing a face 4d away in
    each coordinate. Excluding the two neighboring signs controls how
    far the outer box can extend in either wrong direction. -/
@[expose] public section
namespace SquareHP

abbrev Signs := Bool × Bool

namespace Quadrant

def oriented (b : Bool) (x : ℤ) : ℤ := if b then x else -x
def probe (o : Site) (d : ℤ) (s : Signs) : Site :=
  (o.1 + oriented s.1 (4*d),o.2 + oriented s.2 (4*d))

def Inside (b : Bool) (o z d x : ℤ) :=
  4*d ≤ oriented b (x-o) ∧ oriented b (x-o) ≤ z-10*d

def Square (s : Signs) (o : Site) (z d : ℤ) (x : Site) :=
  Inside s.1 o.1 z d x.1 ∧ Inside s.2 o.2 z d x.2

structure Assigned (D : Box) (o : Site) (z d : ℤ) (s : Signs) : Prop where
  test : D.Trim (2*d) (probe o d s)
  narrow : ∀ x, D.Has x →
    -6*d ≤ oriented s.1 (x.1-o.1) ∧ -6*d ≤ oriented s.2 (x.2-o.2)
  square : ∀ x, Square s o z d x → D.Trim (2*d) x

variable {u v o z d : ℤ}

theorem probe_axis (pos : 0 < d) (wide : 400*d ≤ z) (len : z-d < v-u)
    (lo : u ≤ o+d) (hi : o-d ≤ v) :
    ∃ b : Bool, u+2*d ≤ o + oriented b (4*d) ∧ o + oriented b (4*d) < v-2*d := by
  by_cases h : o+4*d < v-2*d
  · exact ⟨true,by change _ ≤ o+4*d; omega,h⟩
  · exact ⟨false,by change _ ≤ o+ -(4*d); omega,by change o+ -(4*d) < _; omega⟩

theorem assigned_axis {b : Bool} (pos : 0 < d) (len : z-d < v-u)
    (hit : u+2*d ≤ o + oriented b (4*d) ∧ o + oriented b (4*d) < v-2*d)
    (miss : ¬ (u+2*d ≤ o + oriented (!b) (4*d) ∧ o + oriented (!b) (4*d) < v-2*d)) :
    (∀ x, u ≤ x → x ≤ v → -6*d ≤ oriented b (x-o)) ∧
    (∀ x, Inside b o z d x → u+2*d ≤ x ∧ x < v-2*d) := by
  cases b <;> simp [Inside,oriented] at hit miss ⊢ <;> constructor <;> intros <;> omega

variable {D : Box} {p : Site} {T : Set Site}

theorem finds (pos : 0 < d) (wide : 400*d ≤ z) (F : D.Filled T z d) (N : D.Near p d) :
    ∃ s, D.Trim (2*d) (probe p d s) := by
  obtain ⟨x,a,b⟩ := probe_axis pos wide F.width.1 N.1 N.2.1
  obtain ⟨y,c,e⟩ := probe_axis pos wide F.height.1 N.2.2.1 N.2.2.2
  exact ⟨(x,y),a,b,c,e⟩

theorem assign (pos : 0 < d) (F : D.Filled T z d) {s : Signs}
    (t : D.Trim (2*d) (probe p d s)) (only : ∀ a, D.Trim (2*d) (probe p d a) → a = s) :
    Assigned D p z d s := by
  obtain ⟨x,y⟩ := s
  obtain ⟨a,b,c,e⟩ := t
  have X := assigned_axis (o := p.1) (b := x) pos F.width.1 ⟨a,b⟩ (by
    rintro ⟨i,j⟩
    have := congrArg Prod.fst (only (!x,y) ⟨i,j,c,e⟩)
    cases x <;> contradiction)
  have Y := assigned_axis (o := p.2) (b := y) pos F.height.1 ⟨c,e⟩ (by
    rintro ⟨i,j⟩
    have := congrArg Prod.snd (only (x,!y) ⟨a,b,i,j⟩)
    cases y <;> contradiction)
  refine ⟨⟨a,b,c,e⟩,fun q h => ⟨X.1 q.1 h.1 h.2.1,Y.1 q.2 h.2.2.1 h.2.2.2⟩,?_⟩
  exact fun q h => ⟨(X.2 q.1 h.1).1,(X.2 q.1 h.1).2,Y.2 q.2 h.2⟩

end Quadrant
end SquareHP
