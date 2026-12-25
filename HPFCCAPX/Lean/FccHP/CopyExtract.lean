module

public import FccHP.CopyPrefix

/-! Project the decoder output to every copy by searching the edge
numbering. A strict aggregate inequality forces a recoverable copy. -/
@[expose] public section
namespace FccHP.Tripartite
open Coding Graded
variable {r J C D : ℕ} {size nv : Fin J → ℕ}
  {G : ∀ i : Fin J, Tripartite (Fin (nv i)) (size i)}
variable {c : Selection (total r size)} {i : Fin J}

def localPack (r : ℕ) (size : Fin J → ℕ) (c : Selection (total r size))
    (i : Fin J) (j : Fin (copies r size i)) : Selection (size i) :=
  restrictPack (edgeNumber r size) c ⟨i,j⟩

theorem local_packing (h : (repeated r G).Packing c) (i : Fin J)
    (j : Fin (copies r size i)) : (G i).Packing (localPack r size c i j) :=
  restrict_packing (B := fun a : BlockID r size => G a.1) (V := vertexNumber r size nv)
    (E := edgeNumber r size) h ⟨i,j⟩

theorem extract_copy (h : (repeated r G).Packing c)
    (few : C*(total r size-c.size) < copies r size i * size i) :
    ∃ j, C*(size i-(localPack r size c i j).size) < size i := by
  have eq := missing_batch (B := fun a : BlockID r size => G a.1)
    (E := edgeNumber r size) (V := vertexNumber r size nv) h
  rw [Fintype.sum_sigma] at eq
  rw [eq,Finset.mul_sum] at few
  by_contra no
  have all (j : Fin (copies r size i)) :
      size i ≤ C*(size i-(localPack r size c i j).size) :=
    Nat.le_of_not_lt (fun t => no ⟨j,t⟩)
  apply (Nat.not_le_of_gt few)
  apply le_trans _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  rw [Finset.mul_sum]
  have a := Finset.sum_le_sum (s := Finset.univ) (fun j _ => all j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at a
  exact a

end FccHP.Tripartite
