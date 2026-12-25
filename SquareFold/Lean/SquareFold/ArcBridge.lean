module

public import SquareFold.ArcCompute

/-! Reduce each unequal comparison to one-turn order on the physical
arms and an independent guarantee for each of two computed lists. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Alignment
open Match

def arcPart (L : List Offer) (i : Bool) := if i then (divide L).2 else (divide L).1

variable {L : List Offer}

theorem parts_rotated (L : List Offer) (i : Bool) :
    List.IsRotated L (arcPart L i ++ arcPart L (!i)) := by
  cases i with
  | false => exact divide_rotated L
  | true => exact (divide_rotated L).trans List.isRotated_append

theorem part_mem {x : Offer} {i : Bool} (h : x ∈ arcPart L i) : x ∈ L :=
  (parts_rotated L i).mem_iff.mpr (List.mem_append_left _ h)

theorem part_chain {R : Offer → Offer → Prop} (h : onCircle R L) (i : Bool) :
    (arcPart L i).IsChain R := (h _ (parts_rotated L i)).left_of_append

theorem part_nested (n : ℤ) (a : oneTurn left L) (b : oneTurn right L) (i : Bool) :
    (arcPart L i).IsChain (nested n) := by
  cases i with
  | false => exact (divide_nested n a b).1
  | true => exact (divide_nested n a b).2

def PricedParts (n v : ℤ) (L : List Offer) :=
  oneTurn left L ∧ oneTurn right L ∧
    ∀ i, (arcPart L i).IsChain (nested n) → tally (arcPart L i) adjustedPrice ≤ 2*v+1

theorem PricedParts.bound {n v : ℤ} (h : PricedParts n v L) :
    tally L adjustedPrice ≤ 2*(2*v+1) := by
  obtain ⟨a,b,p⟩ := h
  rw [tally_perm (parts_rotated L false).perm,tally_append,two_mul]
  exact add_le_add (p false (part_nested n a b _)) (p _ (part_nested n a b _))

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)

theorem from_parts {v : ℤ} {u : Bool}
    (p : ∀ k < units A, PricedParts (Sites.period w) v (plan d h u k)) :
    Bound d h v := from_lists d h (u := u) fun k e => (p k e).bound

end Alignment

namespace Plans
open Alignment

def ArcBounds (p : Plans) : Prop :=
  ∀ {w : Word} {c : ℕ} {f : Fold w} {e : Bool}, p.Request c f e →
    let r := arms w c
    ∀ h : HardCenter r.1 r.2 (score c f), ∃ u, ∀ k < units r.1,
      PricedParts (Sites.period w) (score c f) (plan (arms_disjoint w c) h.1 u k)

theorem alignments_of_parts {p : Plans} (g : p.ArcBounds) : p.Alignments := by
  intro w c f e q r h
  obtain ⟨u,a⟩ := g q h
  exact from_parts _ _ a

end Plans
end SquareFold
