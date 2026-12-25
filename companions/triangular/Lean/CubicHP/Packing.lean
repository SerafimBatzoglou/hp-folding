module

public import CubicHP.Locality

/-! Edge-disjoint triangles of the original graph. A triple consists
    of the AC, AB and BC edge numbers in that order. -/
@[expose] public section
namespace CubicHP

abbrev EdgeTriple (g : ℕ) := Fin g × Fin g × Fin g

namespace Graph
variable {g M w : ℕ} (G : Graph g)

def triangle (t : EdgeTriple g) :=
  (G.ab t.2.1).1 = (G.ac t.1).1 ∧
  (G.ab t.2.1).2 = (G.bc t.2.2).1 ∧
  (G.bc t.2.2).2 = (G.ac t.1).2

instance triangleDecidable (t : EdgeTriple g) : Decidable (G.triangle t) := by
  unfold triangle
  infer_instance

structure Packing (p : Finset (EdgeTriple g)) : Prop where
  valid : ∀ t ∈ p, G.triangle t
  ac : Set.InjOn (fun t : EdgeTriple g => t.1) ↑p
  ab : Set.InjOn (fun t : EdgeTriple g => t.2.1) ↑p
  bc : Set.InjOn (fun t : EdgeTriple g => t.2.2) ↑p

variable {G} {p : Finset (EdgeTriple g)}

theorem Packing.empty (G : Graph g) : G.Packing ∅ := by
  constructor <;> simp

theorem Packing.bound (h : G.Packing p) : p.card ≤ g := by
  rw [← Finset.card_image_of_injOn h.ac]
  exact (Finset.card_le_univ _).trans (Fintype.card_fin _).le

variable (G) (name : Vertex → Name M w) (pos : 0 < w) (f : Fold (G.word name))

def slice (pos : 0 < w) (f : Fold (G.word name)) (i : Fin M) : Finset (EdgeTriple g) :=
  (Finset.univ ×ˢ (pairs g g)).filter fun t =>
    G.extract name pos f (t.1,i) = some ((t.2.1,i),(t.2.2,i)) ∧ G.triangle t

variable {G name pos f} {i : Fin M} {t u : EdgeTriple g}

theorem mem_slice : t ∈ G.slice name pos f i ↔
    G.extract name pos f (t.1,i) = some ((t.2.1,i),(t.2.2,i)) ∧ G.triangle t := by
  rw [slice,Finset.mem_filter,and_iff_right (Finset.mem_product.mpr ⟨Finset.mem_univ _,mem_pairs _⟩)]

theorem slice_inj (a : t ∈ G.slice name pos f i) (b : u ∈ G.slice name pos f i)
    (eq : t.1 = u.1) : t = u := by
  have h := (mem_slice.mp a).1
  rw [eq] at h
  have e := Option.some.inj (h.symm.trans (mem_slice.mp b).1)
  simp only [Prod.mk.injEq] at e
  exact Prod.ext eq (Prod.ext e.1.1 e.2.1)

theorem slice_packing (G : Graph g) (name : Vertex → Name M w) (pos : 0 < w)
    (f : Fold (G.word name)) (i : Fin M) : G.Packing (G.slice name pos f i) := by
  refine ⟨fun _ h => (mem_slice.mp h).2,fun _ a _ b => slice_inj a b,?_,?_⟩
  · intro t a u b eq
    apply slice_inj a b
    have e := extract_unique (mem_slice.mp a).1 (mem_slice.mp b).1 (.inl (Prod.ext eq rfl))
    exact (Prod.mk.inj e).1
  · intro t a u b eq
    apply slice_inj a b
    have e := extract_unique (mem_slice.mp a).1 (mem_slice.mp b).1 (.inr (Prod.ext eq rfl))
    exact (Prod.mk.inj e).1

end Graph
end CubicHP
