module

public import FccHP.StrandCost

/-! The complete one-word operation. Insert exactly d P letters
between successive strands and do not pad the free ends. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}
variable {xs ys zs : List (Tag q)}

namespace Alphabet
variable {ss : List (List (Tag q))}

def assemble (L : Alphabet q k M) (d : ℕ) : List (List (Tag q)) → Word
  | [] => []
  | x::rest => L.strand x ++
      (spacer (if rest.isEmpty then 0 else d) ++ L.assemble d rest)

@[simp] theorem assemble_nil (L : Alphabet q k M) (d : ℕ) : L.assemble d [] = [] := rfl

@[simp] theorem assemble_one (L : Alphabet q k M) (d : ℕ) (xs : List (Tag q)) :
    L.assemble d [xs] = L.strand xs := by simp [assemble,spacer]

theorem assemble_step (L : Alphabet q k M) (d : ℕ) (xs ys : List (Tag q))
    (ss : List (List (Tag q))) :
    L.assemble d (xs::ys::ss) = L.strand xs ++ (spacer d ++ L.assemble d (ys::ss)) := by
  rw [assemble]; rfl

theorem assemble_ends (L : Alphabet q k M) (d : ℕ) (ss : List (List (Tag q))) :
    EndsP (L.assemble d ss) := by
  induction ss with
  | nil => exact EndsP.nil
  | cons x rest ih =>
    rw [assemble]
    exact EndsP.append (L.strand_ends _) (EndsP.append (spacer_cost L _).ends ih)

theorem assemble_cost (L : Alphabet q k M) (d : ℕ) (legal : ∀ x ∈ ss, L.Legal x) :
    WordCost L (L.assemble d ss) (2*ss.length) := by
  induction ss with
  | nil => exact spacer_cost L 0
  | cons x rest ih =>
    have a := (legal x List.mem_cons_self).cost
    have b := ih (fun y m => legal y (List.mem_cons_of_mem x m))
    rw [assemble,List.length_cons,show 2*(rest.length+1) = 2+(0+2*rest.length) by omega]
    exact a.append ((spacer_cost L _).append b)

theorem assemble_seeds (L : Alphabet q k M) (d : ℕ) (legal : ∀ x ∈ ss, L.Legal x) :
    pieceSeeds (L.assemble d ss) k M = ∅ ∧
      (programSeeds (L.assemble d ss) L).card ≤ 2*ss.length :=
  (L.assemble_cost d legal).seeds

theorem assemble_length (L : Alphabet q k M) (d : ℕ) (ss : List (List (Tag q))) :
    (L.assemble d ss).length =
      (ss.map (fun x => (L.strand x).length)).sum + (ss.length-1)*d := by
  induction ss with
  | nil => simp
  | cons x rest ih =>
    rw [assemble,List.length_append,List.length_append,spacer_length,ih,
      List.map_cons,List.sum_cons,List.length_cons]
    cases rest with
    | nil => simp
    | cons y rest =>
      rw [List.length_cons,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.succ_mul]
      simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false]
      omega

end Alphabet
end FccHP
