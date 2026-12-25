module

public import CubicHP.Extract

/-! The evaluated decoder meets the loss estimate on all unrestricted
    inputs. Its successful outputs are disjoint on either data side. -/
@[expose] public section
namespace CubicHP.Graph
variable {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w)
  (pos : 0 < w) (f : Fold (G.word name))

def found (pos : 0 < w) (f : Fold (G.word name)) :=
  (pairs g M).filter fun p => (G.extract name pos f p).isSome

theorem mem_found {p : Fin g × Fin M} :
    p ∈ G.found name pos f ↔ ∃ u v, G.extract name pos f p = some (u,v) := by
  rw [found,Finset.mem_filter,and_iff_right (mem_pairs _),Option.isSome_iff_exists]
  exact ⟨fun ⟨⟨u,v⟩,h⟩ => ⟨u,v,h⟩,fun ⟨u,v,h⟩ => ⟨(u,v),h⟩⟩

theorem found_count :
    g*M ≤ (G.found name pos f).card + 10^37 * (K w)^6 * (f.deficit+g) := by
  obtain ⟨good,count,ab,bc,_,_,results⟩ := G.local_decoder name pos f
  have sub : good ⊆ G.found name pos f :=
    fun p hp => Finset.mem_filter.mpr ⟨mem_pairs p,(results p hp).found pos⟩
  exact count.trans (Nat.add_le_add_right (Finset.card_le_card sub) _)

theorem extraction :
    g*M ≤ (G.found name pos f).card + 10^37 * (K w)^6 * (f.deficit+g) ∧
    (∀ p u v, G.extract name pos f p = some (u,v) → G.accepts name pos f p u v) ∧
    ∀ p q u v x y, G.extract name pos f p = some (u,v) →
      G.extract name pos f q = some (x,y) → (u = x ∨ v = y) → p = q :=
  ⟨G.found_count name pos f,fun _ _ _ => extract_ok,fun _ _ _ _ _ _ => extract_unique⟩

end CubicHP.Graph
