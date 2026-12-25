module

public import FccHP.TorusRecovery

/-! A perfect matching gives an exact cover by vertex triangles. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}
variable {k l r : Index n m}
variable {k' l' r' : Index n m} {c₀ : Selection (count n m)}
  {L : Finset (Fin m)} {A : Finset (Face n m)}

def Use (M : Scheme n m) (L : Finset (Fin m)) (F : Face n m) :=
  (∃ i p, up p ∧ i ∉ L ∧ F = upper M i p) ∨
  (∃ i p, down p ∧ i ∈ L ∧ F = lower M i p)

theorem Use.real (h : Use M L F) : Triangle M F := by
  rcases h with ⟨i,p,a,_,rfl⟩|⟨i,p,a,_,rfl⟩
  · exact upper_tri M i a
  · exact lower_tri M i a

theorem use_upper (a : up p) : Use M L (upper M i p) ↔ i ∉ L := by
  constructor
  · rintro (⟨j,q,_,l,e⟩|⟨j,q,_,_,e⟩)
    · exact (upper_unique a e).1.symm ▸ l
    · exact (different M j i q p e.symm).elim
  exact fun h => .inl ⟨i,p,a,h,rfl⟩

theorem use_lower (a : down p) : Use M L (lower M i p) ↔ i ∈ L := by
  constructor
  · rintro (⟨j,q,_,_,e⟩|⟨j,q,_,l,e⟩)
    · exact (different M i j p q e).elim
    · exact (lower_unique a e).1.symm ▸ l
  exact fun h => .inr ⟨i,p,a,h,rfl⟩

theorem cover_internal (M : Scheme n m) (L : Finset (Fin m)) (i : Fin m)
    (a : down p) (b : up (across p s)) :
    ∃! F, Use M L F ∧ arc M i p s ∈ F := by
  have which (F : Face n m) (h : Use M L F) (l : arc M i p s ∈ F) :=
    (internal_faces a b).mp ⟨h.real,l⟩
  by_cases m : i ∈ L
  · refine ⟨lower M i p,⟨(use_lower a).mpr m,in_lower.mpr ⟨rfl,rfl⟩⟩,?_⟩
    rintro F ⟨u,l⟩
    rcases which F u l with e|rfl
    · exact e
    · exact ((use_upper b).mp u m).elim
  · refine ⟨upper M i (across p s),⟨(use_upper b).mpr m,in_upper.mpr ⟨rfl,rfl⟩⟩,?_⟩
    rintro F ⟨u,l⟩
    rcases which F u l with rfl|e
    · exact (m ((use_lower a).mp u)).elim
    · exact e

theorem cover_all (matchL : Matching M L) (perfect : L.card = n)
    (w : Link M e.1 e.2) : ∃! F, Use M L F ∧ e ∈ F := by
  obtain ⟨i,p,s,a,l⟩ := w
  change arc M i p s = e at l
  subst e
  by_cases h : up (across p s)
  · exact cover_internal M L i a h
  let d := part (dart p s).1
  obtain ⟨j,r,t⟩ := matchL.complete perfect d (M i d)
  have z : rim p s := ⟨a,h⟩
  refine ⟨lower M j p,⟨(use_lower a).mpr r,
    ((boundary_faces z).mpr ⟨j,t.symm,rfl⟩).2⟩,?_⟩
  rintro F ⟨u,v⟩
  obtain ⟨k,g,rfl⟩ := (boundary_faces z).mp ⟨u.real,v⟩
  have same : k = j := matchL d ((use_lower a).mp u) r (g.symm.trans t.symm)
  rw [same]

end FccHP.Torus
