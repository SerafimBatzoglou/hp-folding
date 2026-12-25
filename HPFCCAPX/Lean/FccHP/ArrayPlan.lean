module

public import FccHP.SquareTiles

/-! Transport each disjoint tile schedule back to the strand
numbers of the one input word. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits n p g d : ℕ} {pos : 0 < bits} {u v : ℤ}
  {V : Type} {G : Tripartite V g} {c : Selection g} {F : Family bits p g}
  {L R : Equiv.Perm (Fin g)} {i : Fin g} {a : Fin 3} {b : Fin 7}
variable {D : Fin (10*g) → Keys} {J : Keys} {k : Grid.Key}

def Arrayed (pos : 0 < bits) (F : Family bits p g) (c : Selection g)
    (L R : Equiv.Perm (Fin g)) (D : Fin (10*g) → Keys) :=
  ∀ i, Tile pos F L R i (row i) (baseZ i) (c i).isSome (fun s => D (address L R (i,s)))

theorem make_array (pos : 0 < bits) (hp : 0 < p) (code : V → Fin p → Bits bits)
    (h : G.Packing c) : ∃ L R D, Arrayed pos (G.family code) c L R D := by
  obtain ⟨L,R,ok⟩ := align_order h
  choose T good using fun i => make_tile pos hp code ok i (row i) (baseZ i)
  let E := Equiv.ofBijective _ (permute L R)
  refine ⟨L,R,fun t => T (E.symm t).1 (E.symm t).2,?_⟩
  intro i
  have eq (s : Slot) : E.symm (address L R (i,s)) = (i,s) := E.symm_apply_apply _
  simp only [eq]
  exact good i

namespace Arrayed
variable (h : Arrayed pos F c L R D)
include h

theorem plan (hg : 0 < g) (hp : 0 < p) :
    Plan pos p g (entry F pos) D := by
  refine ⟨by omega,le_rfl,entry_size F pos,?_,?_,?_⟩
  · intro t k
    obtain ⟨⟨i,s⟩,rfl⟩ := (permute L R).2 t
    exact fun m => loc_index pos hp ((h i).inside s k m)
  · intro t t' ne
    obtain ⟨⟨i,s⟩,rfl⟩ := (permute L R).2 t
    obtain ⟨⟨j,r⟩,rfl⟩ := (permute L R).2 t'
    apply Finset.disjoint_left.mpr
    intro k m w
    have e := loc_unique ((h i).inside s k m) ((h j).inside r k w)
    subst j
    exact Finset.disjoint_left.mp ((h i).sep s r (by rintro rfl; exact ne rfl)) m w
  · intro t
    obtain ⟨⟨i,s⟩,rfl⟩ := (permute L R).2 t
    exact (h i).each s

theorem spare_count : (unused D).card ≤ (g-c.size)*3 := by
  let holes := Finset.univ.filter (fun i => ¬(c i).isSome)
  let S := holes ×ˢ (Finset.univ : Finset (Fin 3))
  have incl : unused D ⊆ S.image (fun x => address L R (x.1,.inl x.2)) := by
    intro t m
    obtain ⟨⟨i,s⟩,rfl⟩ := (permute L R).2 t
    obtain ⟨e,a,rfl⟩ := (h i).used s (Finset.mem_filter.mp m).2
    exact Finset.mem_image.mpr ⟨(i,a),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,Finset.mem_univ _⟩,rfl⟩
  have j : holes.card = g-c.size := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => (c i).isSome)
    rw [Finset.card_univ,Fintype.card_fin] at this
    unfold holes Selection.size
    omega
  refine (Finset.card_le_card incl).trans (Finset.card_image_le.trans ?_)
  simp [S,j]

end Arrayed
end FccHP.Stack
