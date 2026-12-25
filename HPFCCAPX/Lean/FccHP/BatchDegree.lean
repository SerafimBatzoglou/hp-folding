module

public import FccHP.BatchGraph

/-! Counting the six endpoint streams on a disjoint union.
A fiber over a vertex is the image of a single component fiber. -/
@[expose] public section
namespace FccHP.Tripartite
open Coding
variable {I : Type} {s t : I → ℕ} {g n D : ℕ}
  {B : ∀ i, Tripartite (Fin (t i)) (s i)}
  {E : (Σ i, Fin (s i)) ≃ Fin g} {V : (Σ i, Fin (t i)) ≃ Fin n}
  {i j : I} {x y z : Fin (s i)}

def liftOuter (E : (Σ i, Fin (s i)) ≃ Fin g) (i : I) (u : Fin (2*s i)) : Fin (2*g) :=
  if h : u.val < s i then ⟨(idx E i ⟨u.val,h⟩).val,by omega⟩
  else ⟨g+(idx E i ⟨u.val-s i,by omega⟩).val,by omega⟩

def liftStream (E : (Σ i, Fin (s i)) ≃ Fin g) (i : I) (x : Stream (s i)) : Stream g :=
  (Sum.map (idx E i) (liftOuter E i) x.1,x.2)

theorem lift_vertex (x : Stream (s i)) :
    (batch B E V).vertex (liftStream E i x) = idx V i ((B i).vertex x) := by
  rcases x with ⟨x|u,b⟩
  · cases b <;> simp [vertex,name,endpoint,liftStream,ends,batch,batch_row]
  · by_cases h : u.val < s i
    · cases b <;> simp [vertex,name,endpoint,liftStream,liftOuter,h,ends,batch,batch_row]
    · cases b <;> simp [vertex,name,endpoint,liftStream,liftOuter,h,ends,batch,batch_row]

theorem outer_cover (E : (Σ i, Fin (s i)) ≃ Fin g) (u : Fin (2*g)) :
    ∃ i x, u = liftOuter E i x := by
  by_cases l : u.val < g
  · obtain ⟨i,x,h⟩ := idx_cases E ⟨u.val,l⟩
    refine ⟨i,⟨x.val,by omega⟩,?_⟩
    simp only [liftOuter,x.isLt,dite_eq_left,Fin.eta,← h]
  obtain ⟨i,x,h⟩ := idx_cases E ⟨u.val-g,by omega⟩
  refine ⟨i,⟨s i+x.val,by omega⟩,?_⟩
  have e : u.val-g = (idx E i x).val := congrArg Fin.val h
  simp [liftOuter,Fin.ext_iff]
  omega

theorem stream_cover (E : (Σ i, Fin (s i)) ≃ Fin g) (x : Stream g) :
    ∃ i y, x = liftStream E i y := by
  rcases x with ⟨x|u,b⟩
  · obtain ⟨i,a,rfl⟩ := idx_cases E x
    exact ⟨i,(.inl a,b),rfl⟩
  · obtain ⟨i,a,rfl⟩ := outer_cover E u
    exact ⟨i,(.inr a,b),rfl⟩

theorem batch_copies (h : ∀ i, Copies Finset.univ (B i).vertex D) :
    Copies Finset.univ (batch B E V).vertex D := by
  intro v
  obtain ⟨i,a,rfl⟩ := idx_cases V v
  refine le_trans ?_ (h i a)
  refine le_trans ?_ (Finset.card_image_le (f := liftStream E i))
  apply Finset.card_le_card
  intro x m
  obtain ⟨j,y,rfl⟩ := stream_cover E x
  have l := (Finset.mem_filter.mp m).2
  rw [lift_vertex] at l
  have e : j = i := same_idx l
  subst j
  exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,idx_inj V i l⟩,rfl⟩

end FccHP.Tripartite
