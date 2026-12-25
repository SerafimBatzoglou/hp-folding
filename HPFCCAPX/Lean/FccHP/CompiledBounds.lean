module

public import FccHP.EdgeWords

/-! The exceptional-set estimates on the actual binary output,
before decoding the chronological occurrences. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits p g : ℕ}

theorem Family.comparisons (family : Family bits p g) (pos : 0 < bits)
    (f : Fold (family.word pos)) (R T : ℕ)
    (big : 10^12*radius bits ≤ R) (align : 100*R ≤ T) :
    ∃ E F G : Finset (Idx (family.word pos)),
      E.card * (T+1) ≤
        f.deficit * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs (family.word pos)).card * (24*R+13)) * (2*R+1)^3 ∧
      F.card * (2*(R/1000)+1) ≤ (hs (family.word pos)).card * 12 * Fold.tipCost (cap bits) ∧
      G.card ≤ (E.card + F.card + 20*g) * (4*radius bits+1)^3 ∧
      ∀ i : Idx (family.word pos), i ∉ G → Center i → f.Compares bits pos i := by
  obtain ⟨_,_,empty,small⟩ := family.bounds pos
  obtain ⟨E,F,G,c1,c2,c3,h⟩ := f.compare_packets bits R T pos big align
  rw [empty,Finset.card_empty,Nat.add_zero] at c1
  exact ⟨E,F,G,c1,c2,c3.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left small _)),h⟩

end FccHP.Seven
