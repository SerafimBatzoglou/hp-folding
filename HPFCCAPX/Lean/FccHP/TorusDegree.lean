module

public import FccHP.TorusEnds

/-! All occurrences of a vertex in the actual six stream groups
are charged to distinct incident directed arcs with a marked end. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}
variable {k l r : Index n m}

open Tripartite Coding

abbrev Port (n m : ℕ) := (Side × Index n m) × Bool

def streamID (z : Port n m) : Stream (count n m) :=
  if z.1.1 = 0 then (.inr ⟨z.1.2.val,by omega⟩,z.2)
  else if z.1.1 = 1 then (.inr ⟨count n m+z.1.2.val,by omega⟩,z.2)
  else (.inl z.1.2,!z.2)

theorem stream_full : Function.Surjective (streamID (n := n) (m := m)) := by
  rintro ⟨k|k,b⟩
  · exact ⟨((2,k),!b),by simp [streamID]⟩
  by_cases u : k.val < count n m
  · exact ⟨((0,⟨k.val,u⟩),b),rfl⟩
  refine ⟨((1,⟨k.val-count n m,by omega⟩),b),?_⟩
  simp [streamID,Fin.ext_iff]
  omega

def charge (M : Scheme n m) (z : Port n m) := (row M z.1.1 z.1.2,z.2)

theorem stream_vertex (M : Scheme n m) (z : Port n m) :
    (graph M).vertex (streamID z) = vid n m (pick (charge M z).1 (charge M z).2) := by
  rcases z with ⟨⟨d,k⟩,b⟩
  have l : k.val < count n m := k.isLt
  fin_cases d <;> cases b <;>
    simp [streamID,vertex,name,endpoint,ends,graph,nameArc,charge,pick,l]

theorem charge_inj (h : Full M) : Function.Injective (charge M) := by
  rintro ⟨⟨d,k⟩,a⟩ ⟨⟨t,l⟩,b⟩ e
  obtain ⟨q,rfl⟩ := Prod.mk.inj e
  have f := (row_link h d k).2
  rw [q,(row_link h t l).2] at f
  subst t
  obtain rfl := row_inj h d q
  rfl

theorem degree (full : Full M) (h : Bounded M) :
    Copies Finset.univ (graph M).vertex 36 := by
  intro v
  obtain ⟨a,rfl⟩ := (vid n m).surjective v
  let P := Finset.univ.filter (fun z : Port n m => pick (charge M z).1 (charge M z).2 = a)
  have cover : Finset.univ.filter (fun i => (graph M).vertex i = vid n m a) ⊆ P.image streamID := by
    intro i e
    obtain ⟨z,rfl⟩ := stream_full i
    have l := (Finset.mem_filter.mp e).2
    rw [stream_vertex] at l
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(vid n m).injective l⟩,rfl⟩
  refine (Finset.card_le_card cover).trans (Finset.card_image_le.trans ?_)
  rw [← Finset.card_image_of_injective P (charge_inj full)]
  refine le_trans ?_ (potential_count h a)
  apply Finset.card_le_card
  intro e l
  obtain ⟨z,t,rfl⟩ := Finset.mem_image.mp l
  exact potential_mem (charge M z).1 (row_link full z.1.1 z.1.2).1 (Finset.mem_filter.mp t).2

end FccHP.Torus
