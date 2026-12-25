module

public import FccHP.TorusRimTable
public import Mathlib.Tactic.Tauto

/-! Color classes of arcs. Each triangle contains one arc starting
at each color. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}

def color (a : Node n m) := tone a.1
def hue (e : Arc n m) := color e.1

theorem Link.color (h : Link M a b) : Torus.color b = inc (Torus.color a) := h.step.color

theorem three_colors {r d u : Side} (a : d = inc r) (b : u = inc d) :
    r ≠ d ∧ d ≠ u ∧ u ≠ r ∧ ∀ s, s = r ∨ s = d ∨ s = u := by
  subst u d
  fin_cases r <;> decide

theorem Triangle.link (h : Triangle M F) (l : e ∈ F) : Link M e.1 e.2 := by
  obtain ⟨a,b,c,x,y,z,rfl⟩ := h
  simp only [tri,Finset.mem_insert,Finset.mem_singleton] at l
  rcases l with rfl|rfl|rfl
  · exact x
  · exact y
  · exact z

theorem Triangle.one_color (h : Triangle M F) (d : Side) : ∃! e, e ∈ F ∧ hue e = d := by
  obtain ⟨a,b,c,x,y,z,rfl⟩ := h
  obtain ⟨l,r,w,all⟩ := three_colors x.color y.color
  rcases all d with rfl|rfl|rfl
  · refine ⟨(a,b),⟨by simp [tri],rfl⟩,?_⟩
    rintro e ⟨m,k⟩
    simp only [tri,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · rfl
    · exact (l k.symm).elim
    · exact (w k).elim
  · refine ⟨(b,c),⟨by simp [tri],rfl⟩,?_⟩
    rintro e ⟨m,k⟩
    simp only [tri,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact (l k).elim
    · rfl
    · exact (r k.symm).elim
  · refine ⟨(c,a),⟨by simp [tri],rfl⟩,?_⟩
    rintro e ⟨m,k⟩
    simp only [tri,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact (w k.symm).elim
    · exact (r k).elim
    · rfl

def inside (M : Scheme n m) (i : Fin m) (p : Point) (d : Side) : Arc n m :=
  let a := tag M i (east p)
  let b := tag M i (north p)
  let c := tag M i p
  if color a = d then (a,b) else if color b = d then (b,c) else (c,a)

theorem inside_spec (M : Scheme n m) (i : Fin m) (p : Point) (d : Side) :
    inside M i p d ∈ upper M i p ∧ hue (inside M i p d) = d := by
  have x : Step (east p) (north p) := dart_step p 0
  have y : Step (north p) p := .inr (.inl (by simp [south,north,pred_succ]))
  have tr := (three_colors x.color y.color).2.2.2 d
  simp only [inside,upper,tri,Finset.mem_insert,Finset.mem_singleton,hue,color,show ∀ w,
    (tag M i w).1 = w from fun _ => rfl]
  split
  · exact ⟨.inl rfl,by assumption⟩
  split
  · exact ⟨.inr (.inl rfl),by assumption⟩
  · exact ⟨.inr (.inr rfl),by rw [eq_comm]; tauto⟩

end FccHP.Torus
