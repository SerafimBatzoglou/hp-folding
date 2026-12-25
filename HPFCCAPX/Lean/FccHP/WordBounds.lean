module

public import FccHP.VisitStats

/-! Length, H count and seed bounds at the exact FINITE spacer
length. These hold for any legal schedule within the visit limit. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}

namespace Alphabet
variable {ss : List (List (Tag q))}

theorem assemble_bounds (L : Alphabet q k M) (d : ℕ)
    (size : ∀ x ∈ ss, x.length ≤ n) :
    (L.assemble d ss).length ≤ ss.length*(n*(2*M+1)+d) ∧
    (hs (L.assemble d ss)).card ≤ ss.length*(n*(M+1)) := by
  induction ss with
  | nil =>
    have empty : hs [] = ∅ := hs_spacer 0
    simp [empty]
  | cons x xs ih =>
    obtain ⟨len,num⟩ := ih (fun y m => size y (List.mem_cons_of_mem x m))
    have bound := size x List.mem_cons_self
    have lo := (L.strand_length x).trans (Nat.mul_le_mul_right (2*M+1) bound)
    have h := (L.strand_h x).trans (Nat.mul_le_mul_right (M+1) bound)
    rw [assemble,List.length_append,List.length_append,spacer_length,hs_append,hs_append,
      hs_spacer,Finset.card_empty,List.length_cons,Nat.succ_mul xs.length,Nat.succ_mul xs.length]
    split <;> omega

end Alphabet

namespace Seven
open Alphabet

def spacing (bits packets edges : ℕ) :=
  10^5*(edges+period bits*packets*cap bits+100)

def limit (bits packets : ℕ) := 3*(period bits*packets)/2

def write (bits : ℕ) (pos : 0 < bits) (packets edges : ℕ)
    (ss : List (List (Tag (period bits)))) :=
  (seven bits pos).assemble (spacing bits packets edges-1) ss

theorem statistics {bits packets edges : ℕ} {pos : 0 < bits}
    {ss : List (List (Tag (period bits)))} (total : ss.length = 10*edges)
    (legal : ∀ x ∈ ss, (seven bits pos).Legal x)
    (size : ∀ x ∈ ss, x.length ≤ limit bits packets) :
    let W := write bits pos packets edges ss
    W.length ≤ 10*edges*(limit bits packets*(2*cap bits+1)+(spacing bits packets edges-1)) ∧
    (hs W).card ≤ 10*edges*(limit bits packets*(cap bits+1)) ∧
    pieceSeeds W (base bits) (cap bits) = ∅ ∧
    (programSeeds W (seven bits pos)).card ≤ 20*edges := by
  have bounds := (seven bits pos).assemble_bounds (spacing bits packets edges-1) size
  have seeds := (seven bits pos).assemble_seeds (spacing bits packets edges-1) legal
  rw [total] at bounds seeds
  exact ⟨bounds.1,bounds.2,seeds.1,seeds.2.trans (by omega)⟩

end Seven
end FccHP
