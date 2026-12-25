module

public import SquareFold.TokenReading
public import SquareFold.JointBridge

/-! It suffices to realize the explicit row bills for one priority
in the unequal cases which survive the center-only comparison. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Alignment
variable {w : Word} {A B : Finset (Idx w)} {v : ℤ}

def Bound (d : Disjoint A B) (h : units B < units A) (v : ℤ) : Prop :=
  ∃ u, directions d h u ≤ 2*units A*(2*v+1) + 4*(edges (centers A) B).card

theorem Bound.center {d : Disjoint A B} {h : units B < units A} (z : Bound d h v) :
    directedCost A B v ≤ 4*allowance A B := by
  obtain ⟨u,g⟩ := z
  have t := directed d h u (p := (edges (centers A) B).card) (T := 2*v+1) g
  have n : 0 ≤ (reading d h false).countFlags * (reading d h true).countFlags :=
    mul_nonneg (flags_nonneg _) (flags_nonneg _)
  have e : ((edges (centers A) B).card:ℤ) ≤ allowance A B := by
    simpa only [allowance,Nat.cast_min] using Int.ofNat_le.mpr (center_edges A B)
  unfold directedCost
  omega

end Alignment

namespace Plans

def Alignments (p : Plans) : Prop :=
  ∀ {w : Word} {c : ℕ} {f : Fold w} {e : Bool}, p.Request c f e →
    let r := arms w c
    ∀ h : HardCenter r.1 r.2 (score c f),
      Alignment.Bound (arms_disjoint w c) h.1 (score c f)

theorem difficult_of_alignments {p : Plans} (g : p.Alignments) : p.Difficult :=
  fun q h => (g q h).center

end Plans
end SquareFold
