module

public import FccHP.TorusUnique

/-! These are the full lists of triangles through a given side
in a glued graph. They apply to repeated triples as well. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}

theorem internal_faces (a : down p) (b : up (across p s)) :
    Triangle M F ∧ arc M i p s ∈ F ↔ F = lower M i p ∨ F = upper M i (across p s) := by
  rw [triangle_iff]
  constructor
  · rintro ⟨(⟨j,q,_,rfl⟩|⟨j,q,_,rfl⟩),e⟩
    · obtain ⟨rfl,h⟩ := in_upper.mp e
      obtain rfl := arc_private a b h
      exact .inr rfl
    · obtain ⟨rfl,h⟩ := in_lower.mp e
      obtain rfl := arc_private a b h
      exact .inl rfl
  · rintro (rfl|rfl)
    · exact ⟨.inr ⟨i,p,a,rfl⟩,in_lower.mpr ⟨rfl,rfl⟩⟩
    · exact ⟨.inl ⟨i,_,b,rfl⟩,in_upper.mpr ⟨rfl,rfl⟩⟩

theorem boundary_faces (a : rim p s) :
    Triangle M F ∧ arc M i p s ∈ F ↔
      ∃ j, M i (part (dart p s).1) = M j (part (dart p s).1) ∧ F = lower M j p := by
  rw [triangle_iff]
  constructor
  · rintro ⟨(⟨j,q,b,rfl⟩|⟨j,q,_,rfl⟩),e⟩
    · obtain ⟨rfl,_⟩ := in_upper.mp e
      exact (a.2 b).elim
    · obtain ⟨rfl,h⟩ := in_lower.mp e
      exact ⟨j,(arc_shared a).mp h,rfl⟩
  · rintro ⟨j,l,rfl⟩
    exact ⟨.inr ⟨j,p,a.1,rfl⟩,in_lower.mpr ⟨rfl,(arc_shared a).mpr l⟩⟩

end FccHP.Torus
