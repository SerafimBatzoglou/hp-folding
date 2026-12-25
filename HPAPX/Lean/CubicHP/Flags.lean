module

public import CubicHP.BestSlice

/-! The exact property required of the local code. Each incidence
    contains the endpoint bit, strand type, edge and packet number. -/
@[expose] public section
namespace CubicHP
variable {g M w : ℕ}

def Involved (p u v : Fin g × Fin M) (x : StreamPacket g M) :=
  x.2 = (none,p) ∨ x.2 = (some .AB,u) ∨ x.2 = (some .BC,v)

namespace Graph
variable (G : Graph g) (name : Vertex → Name M w)

def Separates (pos : 0 < w) (f : Fold (G.word name)) (flags : Finset (StreamPacket g M)) :=
  ∀ x y : StreamPacket g M, x ∉ flags → y ∉ flags →
    G.site name pos f x.2 ∈ box (2000*K w) (G.site name pos f y.2) →
    name (G.vertexAt x) x.2.2.2 = name (G.vertexAt y) y.2.2.2 →
    G.vertexAt x = G.vertexAt y ∧ x.2.2.2 = y.2.2.2

variable {G name} {pos : 0 < w} {f : Fold (G.word name)}
  {flags : Finset (StreamPacket g M)} {p u v : Fin g × Fin M}

theorem Separates.triangle (h : G.Separates name pos f flags)
    (a : G.accepts name pos f p u v)
    (clean : ∀ x, Involved p u v x → x ∉ flags) :
    G.triangle (p.1,u.1,v.1) ∧ u.2 = p.2 ∧ v.2 = p.2 := by
  have ac (b : Bool) : (b,none,p) ∉ flags := clean _ (.inl rfl)
  have ab (b : Bool) : (b,some Side.AB,u) ∉ flags := clean _ (.inr (.inl rfl))
  have bc (b : Bool) : (b,some Side.BC,v) ∉ flags := clean _ (.inr (.inr rfl))
  obtain ⟨A,B,C⟩ := a.near
  obtain ⟨xa,pa⟩ := h _ _ (ab false) (ac false) A a.2.2.1
  obtain ⟨xb,_⟩ := h _ _ (ab true) (bc false) (box_symm B) a.2.2.2.1
  obtain ⟨xc,pc⟩ := h _ _ (bc true) (ac true) C a.2.2.2.2
  exact ⟨⟨Vertex.A.inj xa,Vertex.B.inj xb,Vertex.C.inj xc⟩,pa,pc⟩

theorem Separates.cover (h : G.Separates name pos f flags)
    (eq : G.extract name pos f p = some (u,v))
    (clean : ∀ x, Involved p u v x → x ∉ flags) :
    p ∈ G.covered name pos f := by
  obtain ⟨tri,x,y⟩ := h.triangle (extract_ok eq) clean
  refine Finset.mem_biUnion.mpr ⟨p.2,Finset.mem_univ _,Finset.mem_image.mpr
    ⟨(p.1,u.1,v.1),mem_slice.mpr ⟨?_,tri⟩,rfl⟩⟩
  change G.extract name pos f (p.1,p.2) = some ((u.1,p.2),(v.1,p.2))
  rw [eq]
  exact congrArg some (Prod.ext (Prod.ext rfl x) (Prod.ext rfl y))

end Graph
end CubicHP
