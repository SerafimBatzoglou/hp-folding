module

public import FccHP.TorusGlue

/-! The three directed edges of an oriented triangle are recorded
as a set. This makes the choice of first vertex immaterial. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}

abbrev Face (n m : ℕ) := Finset (Arc n m)
def tri (a b c : Node n m) : Face n m := {(a,b),(b,c),(c,a)}

def upper (M : Scheme n m) (i : Fin m) (q : Point) : Face n m :=
  tri (tag M i (east q)) (tag M i (north q)) (tag M i q)

def lower (M : Scheme n m) (i : Fin m) (q : Point) : Face n m :=
  tri (tag M i (east q)) (tag M i (north q)) (tag M i (east (north q)))

variable {F : Face n m}

def Triangle (M : Scheme n m) (F : Face n m) :=
  ∃ a b c, Link M a b ∧ Link M b c ∧ Link M c a ∧ F = tri a b c

theorem rotate (a b c : Node n m) : tri a b c = tri b c a := by
  ext w
  simp only [tri,Finset.mem_insert,Finset.mem_singleton]
  rw [or_comm,or_assoc]

theorem mem_lower : e ∈ lower M i q ↔ ∃ s, e = arc M i q s := by
  simp only [lower,tri,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨2,h⟩
    · exact ⟨1,h⟩
  · rintro ⟨s,rfl⟩
    fin_cases s
    · exact .inl rfl
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)

theorem mem_upper : e ∈ upper M i p ↔ ∃ s, e = arc M i (opposite p s) s := by
  simp only [upper,tri,Finset.mem_insert,Finset.mem_singleton,arc,dart_up]
  constructor
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨s,rfl⟩
    fin_cases s
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

theorem tri_of_links (h : ∀ e ∈ tri a b c, Link M e.1 e.2) :
    Triangle M (tri a b c) :=
  ⟨a,b,c,h (a,b) (by simp [tri]),h (b,c) (by simp [tri]),h (c,a) (by simp [tri]),rfl⟩

theorem upper_tri (M : Scheme n m) (i : Fin m) (h : up p) : Triangle M (upper M i p) := by
  apply tri_of_links
  intro e m
  obtain ⟨s,rfl⟩ := mem_upper.mp m
  exact ⟨i,_,s,opposite_alive h s,rfl⟩

theorem lower_tri (M : Scheme n m) (i : Fin m) (h : down p) : Triangle M (lower M i p) := by
  apply tri_of_links
  intro e m
  obtain ⟨s,rfl⟩ := mem_lower.mp m
  exact ⟨i,p,s,h,rfl⟩

end FccHP.Torus
