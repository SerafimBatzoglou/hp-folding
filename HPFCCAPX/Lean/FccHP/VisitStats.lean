module

public import FccHP.HLetters

/-! Each visit has exactly one H from every PH or HP pair,
in addition to its distinguished middle. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}
variable {xs ys zs : List (Tag q)}

theorem hs_pairs (c : Letter) (n : ℕ) : (hs (pairs c n)).card = n := by
  have pos (i : Idx (pairs c n)) : i.val < 2*n := by
    have := pairs_length c n
    omega
  have mark (i : Idx (pairs c n)) :
      i ∈ hs (pairs c n) ↔ i.val%2 = if c = P then 1 else 0 := by
    rw [mem_hs,pairs_read]
    cases c <;> simp [zig,Letter.swap]
  conv_rhs => rw [← Finset.card_range n]
  apply Finset.card_bij (fun i _ => i.val/2)
  · intro i _
    rw [Finset.mem_range]
    have := pos i
    omega
  · intro i hi j hj eq
    have := (mark i).mp hi
    have := (mark j).mp hj
    exact Fin.ext (by omega)
  · intro r hr
    rw [Finset.mem_range] at hr
    let bit := if c = P then 1 else 0
    have small : bit ≤ 1 := by unfold bit; split <;> omega
    let i : Idx (pairs c n) := ⟨2*r+bit,by rw [pairs_length]; omega⟩
    refine ⟨i,(mark i).mpr ?_,?_⟩
    · change (2*r+bit)%2 = bit
      omega
    · dsimp [i]; omega

namespace Alphabet

theorem visit_h (L : Alphabet q k M) (a : Tag q) :
    (hs (L.visit a)).card = L.half a.flip+1+L.half a := by
  have one : (hs [H]).card = 1 := by decide
  rw [visit,hs_append,hs_append,hs_pairs,hs_pairs,one,Nat.add_assoc]

theorem visit_h_bound (L : Alphabet q k M) (a : Tag q) :
    (hs (L.visit a)).card ≤ M+1 := by
  rw [visit_h]
  have := L.upper a.label
  have := L.upper a.flip.label
  unfold half
  omega

theorem strand_h (L : Alphabet q k M) (xs : List (Tag q)) :
    (hs (L.strand xs)).card ≤ xs.length*(M+1) := by
  induction xs with
  | nil =>
    have empty : hs [] = ∅ := hs_spacer 0
    simp [empty]
  | cons a xs ih =>
    rw [strand_cons,hs_append,List.length_cons,Nat.succ_mul]
    have := L.visit_h_bound a
    omega

end Alphabet
end FccHP
