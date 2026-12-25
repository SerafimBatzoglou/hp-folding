module

public import SquareHP.TriplePacking
public import CubicHP.Streams
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.FinRange

/-! List triangles in AC, AB, BC order. Keep index labels even
    if different vertex classes have the same numerical names. -/
@[expose] public section
namespace SquareHP.Bridge
open Rails.TripleList
variable {g : ℕ} (G : CubicHP.Graph g)

def allRows (g : ℕ) : List (Triple g) :=
  (List.finRange g).product ((List.finRange g).product (List.finRange g))

def triangles := (allRows g).filter (fun t => decide (G.triangle t))

theorem triangle_mem (t : Triple g) : t ∈ triangles G ↔ G.triangle t := by
  rcases t with ⟨a,b,c⟩
  simp [triangles,allRows]

theorem distinct : (triangles G).Nodup := by
  have h := List.nodup_finRange g
  exact (h.product (h.product h)).filter _

def atA (e : Fin g) := Finset.univ.filter fun i => (G.ab i).1 = (G.ac e).1
def atC (e : Fin g) := Finset.univ.filter fun i => (G.bc i).2 = (G.ac e).2

theorem degreeA {Δ : ℕ} (h : G.degreeBound Δ) (e : Fin g) : (atA G e).card ≤ Δ := by
  refine (Finset.card_le_card_of_injOn
    (fun i : Fin g => (false,some CubicHP.Side.AB,i,(0:Fin 1))) ?_ ?_).trans
      (h (.A (G.ac e).1))
  · intro i hi
    exact Finset.mem_filter.mpr ⟨CubicHP.mem_streams _,
      congrArg CubicHP.Vertex.A (Finset.mem_filter.mp hi).2⟩
  intro i _ j _ eq
  exact congrArg (fun x : CubicHP.StreamPacket g 1 => x.2.2.1) eq

theorem degreeC {Δ : ℕ} (h : G.degreeBound Δ) (e : Fin g) : (atC G e).card ≤ Δ := by
  refine (Finset.card_le_card_of_injOn
    (fun i : Fin g => (true,some CubicHP.Side.BC,i,(0:Fin 1))) ?_ ?_).trans
      (h (.C (G.ac e).2))
  · intro i hi
    exact Finset.mem_filter.mpr ⟨CubicHP.mem_streams _,
      congrArg CubicHP.Vertex.C (Finset.mem_filter.mp hi).2⟩
  intro i _ j _ eq
  exact congrArg (fun x : CubicHP.StreamPacket g 1 => x.2.2.1) eq

theorem sparse (h : G.degreeBound 36) : (triangles G).length ≤ 1296*g := by
  let F (i : Fin g) := ({i} : Finset (Fin g)) ×ˢ (atA G i ×ˢ atC G i)
  have sub : (triangles G).toFinset ⊆ Finset.univ.biUnion F := by
    rintro ⟨a,b,c⟩ w
    have e := (triangle_mem G _).mp (List.mem_toFinset.mp w)
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _,Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.2.2⟩⟩⟩⟩
  have bound (i) (_ : i ∈ Finset.univ) : (F i).card ≤ 1296 := by
    unfold F
    rw [Finset.card_product,Finset.card_singleton,one_mul,
      Finset.card_product]
    exact Nat.mul_le_mul (degreeA G h i) (degreeC G h i)
  rw [← List.toFinset_card_of_nodup (distinct G),Nat.mul_comm]
  have result := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ _ bound)
  rwa [Finset.card_univ,Fintype.card_fin] at result

end SquareHP.Bridge
