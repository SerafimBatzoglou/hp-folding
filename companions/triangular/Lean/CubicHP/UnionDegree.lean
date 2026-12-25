module

public import CubicHP.UnionGraph

/-! All occurrences of a vertex belong to the same component,
    so the degree bound is unchanged. -/
@[expose] public section
namespace CubicHP.Threshold.Bundle
variable {I : Type} {n : I → ℕ} {g : ℕ} (B : Bundle I n g)

def liftVertex (i : I) : Vertex → Vertex
  | .A x => .A (B.mark i x)
  | .B x => .B (B.mark i x)
  | .C x => .C (B.mark i x)

theorem lifts_eq {i j : I} {v w : Vertex} (e : B.liftVertex i v = B.liftVertex j w) :
    i = j ∧ v = w := by
  cases v <;> cases w <;> simp only [liftVertex,reduceCtorEq,Vertex.A.injEq,Vertex.B.injEq,
    Vertex.C.injEq] at e ⊢ <;> exact B.marked e

def liftStream (i : I) (a : StreamPacket (n i) 1) : StreamPacket g 1 :=
  (a.1,a.2.1,B.edge i a.2.2.1,a.2.2.2)

theorem streams_cover (a : StreamPacket g 1) : ∃ i x, B.liftStream i x = a := by
  obtain ⟨b,s,e,f⟩ := a
  obtain ⟨i,x,rfl⟩ := B.every e
  exact ⟨i,(b,s,x,f),rfl⟩

theorem on_stream (i : I) (a : StreamPacket (n i) 1) :
    B.union.vertexAt (B.liftStream i a) = B.liftVertex i ((B.graph i).vertexAt a) := by
  rcases a with ⟨b,s,e,f⟩
  cases b <;> rcases s with _|(_|_) <;>
    simp only [Graph.vertexAt,Graph.endpoint,liftStream,union,ends_edge,liftVertex]

theorem degree {Δ : ℕ} (h : ∀ i, (B.graph i).degreeBound Δ) : B.union.degreeBound Δ := by
  intro v
  let S := (streams g 1).filter (fun a => B.union.vertexAt a = v)
  change S.card ≤ Δ
  by_cases empty : S = ∅
  · simp [empty]
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨i,x,rfl⟩ := B.streams_cover a
  have eq := (Finset.mem_filter.mp ha).2
  rw [on_stream] at eq
  let w := (B.graph i).vertexAt x
  let T := (streams (n i) 1).filter (fun b => (B.graph i).vertexAt b = w)
  have sub : S ⊆ T.image (B.liftStream i) := by
    intro b hb
    obtain ⟨j,y,rfl⟩ := B.streams_cover b
    have e := (Finset.mem_filter.mp hb).2
    rw [on_stream] at e
    obtain ⟨rfl,k⟩ := B.lifts_eq (e.trans eq.symm)
    exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨mem_streams _,k⟩,rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (h i w))

end CubicHP.Threshold.Bundle
