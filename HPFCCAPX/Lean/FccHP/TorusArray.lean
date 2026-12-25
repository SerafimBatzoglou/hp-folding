module

public import FccHP.TorusTable

/-! The constructed rows enumerate exactly the arcs of each color,
including all internal edges and one rim per element. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}

theorem row_link (h : Full M) (d : Side) (k : Fin (count n m)) :
    Link M (row M d k).1 (row M d k).2 ∧ hue (row M d k) = d := by
  unfold row
  rcases (number n m).symm k with ⟨i,t⟩|⟨r,v,b⟩
  · obtain ⟨a,l⟩ := inside_spec M i (anchor t) d
    exact ⟨(upper_tri M i (anchor_up t)).link a,l⟩
  · obtain ⟨i,rfl⟩ := h r v
    rw [readArc,outside_eq]
    obtain ⟨x,_,y⟩ := slot_facts r d b
    exact ⟨⟨i,_,_,x.1,rfl⟩,y⟩

theorem row_at (M : Scheme n m) (d : Side) (k : Key n m) :
    row M d (number n m k) = readArc M d k := by rw [row,Equiv.symm_apply_apply]

theorem arc_row (M : Scheme n m) (i : Fin m) (s : Side) (a : down p) :
    ∃ k, row M (hue (arc M i p s)) k = arc M i p s := by
  let d := hue (arc M i p s)
  by_cases t : up (across p s)
  · obtain ⟨j,h⟩ := anchor_exists t
    refine ⟨number n m (.inl (i,j)),?_⟩
    rw [row_at,readArc,h]
    have l : arc M i p s ∈ upper M i (across p s) := in_upper.mpr ⟨rfl,rfl⟩
    exact ((upper_tri M i t).one_color d).unique (inside_spec _ _ _ d) ⟨l,rfl⟩
  · obtain ⟨r,u,b,e⟩ := slot_exists ⟨a,t⟩
    have l : hue (arc M i p s) = u := by
      change shade (p,s) = u
      rw [e,(slot_facts r u b).2.2]
    refine ⟨number n m (.inr (r,M i r,b)),?_⟩
    rw [row_at,readArc,l,outside_eq,← e]

theorem Link.row_exists (h : Link M a b) :
    ∃ k, row M (Torus.color a) k = (a,b) := by
  obtain ⟨i,q,s,l,e⟩ := h
  have c := arc_row M i s l
  rw [e] at c
  exact c

theorem row_iff (h : Full M) (d : Side) :
    (∃ k, row M d k = e) ↔ Link M e.1 e.2 ∧ hue e = d := by
  constructor
  · rintro ⟨i,rfl⟩
    exact row_link h d i
  · rintro ⟨l,rfl⟩
    exact l.row_exists

end FccHP.Torus
