module

public import FccHP.TorusChosen

/-! Exactly three uncovered edges per missing triangle, for any
packing of the three arrays. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}
variable {k l r : Index n m}
variable {k' l' r' : Index n m} {c₀ : Selection (count n m)}
  {L : Finset (Fin m)} {A : Finset (Face n m)}

def pool (M : Scheme n m) := Finset.univ.image (readAt M)
def holes (M : Scheme n m) (A : Finset (Face n m)) := pool M \ A.biUnion id

theorem pool_iff (h : Full M) : e ∈ pool M ↔ Link M e.1 e.2 := by
  rw [pool,Finset.mem_image]
  constructor
  · rintro ⟨⟨d,k⟩,_,rfl⟩
    exact (row_link h d k).1
  · intro v
    obtain ⟨k,l⟩ := v.row_exists
    exact ⟨(hue e,k),Finset.mem_univ _,l⟩

theorem covered {M : Scheme n m} (h : e ∈ pool M) :
    e ∉ holes M A ↔ ∃ F ∈ A, e ∈ F := by
  simp [holes,h]

theorem hole_count (h : Full M) (ok : (graph M).Packing c₀) :
    (holes M (chosen M c₀)).card = 3*(count n m-c₀.size) := by
  have P := packed h ok
  have sub : (chosen M c₀).biUnion id ⊆ pool M := by
    intro e a
    obtain ⟨F,m,w⟩ := Finset.mem_biUnion.mp a
    exact (pool_iff h).mpr ((P.legal F m).link w)
  have dis : Set.PairwiseDisjoint (chosen M c₀ : Set (Face n m)) id := by
    intro F a H b ne
    exact Finset.disjoint_left.mpr (fun _ l r => ne (P.unique a b l r))
  have t : ∀ F ∈ chosen M c₀, (id F).card = 3 := by
    intro F m
    obtain ⟨k,l,r,_,rfl⟩ := chosen_iff.mp m
    exact face_card h k l r
  rw [holes,Finset.card_sdiff_of_subset sub,Finset.card_biUnion dis,
    Finset.sum_congr rfl t,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,chosen_card h,
    pool,Finset.card_image_of_injective _ (readAt_inj h)]
  simp only [Finset.card_univ,Fintype.card_prod,Index,Side,Fintype.card_fin]
  omega

end FccHP.Torus
