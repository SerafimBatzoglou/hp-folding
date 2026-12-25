module

public import HP3D.RunTradePrice

/-! Identify a complete streak of two misses, possibly strictly inside a longer run of unmatched gaps. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Isolated
open Run Terminal Trade

def left (z : Scene) :=
  M (low (Trade.prev z)) ∧ (D (Trade.prev (Trade.prev z)) → ¬M (low (Trade.prev (Trade.prev z)))) ∧
    (¬D (Trade.prev (Trade.prev z)) → Y (low (Trade.prev z)) ∨
      F (low (Trade.prev z)) ∧ M (low (low (Trade.prev z))))

def right (z : Scene) :=
  sees positive (low z) ∧ (F (low z) → M (low (low z)) ∧ ¬Y (low (low z))) ∧
    (D (next z) → ¬M (low (next z)))

def rare (z : Scene) := ¬(¬D (Trade.prev (Trade.prev z)) ∧ ¬D (next z) ∧ Y (low (Trade.prev z)) ∧ Y (low z))
def pattern (z : Scene) := D (Trade.prev z) ∧ D z ∧ left z ∧ right z ∧ rare z

theorem positiveM {z : Scene} (h : sees positive z) : M z := by
  rw [M,read_test,reserved,Bool.or_eq_true]
  exact .inl ((read_test ..).mp h)

theorem not_payable : ∀ᶠ z in bulk, right z → ¬payable z := by
  filter_upwards [below.via donation,below.via (below.via empty_iff),zero_iff] with z u v b h
  have l : ¬access z := by
    rintro (a|a)
    · exact (v.mp a.2).1 (h.2.1 a.1).1
    exact (u a).2.2 h.1
  rintro ((⟨_,g|g⟩|⟨_,g⟩)|p)
  · exact l g
  · exact (h.2.1 (FL_info g.1).1).2 g.2
  · exact l g
  exact l (b.mp p).2.2.2

theorem starts : ∀ᶠ z in bulk, F z → D (next z) → F (low z) → M (low (low z)) → erased z := by
  filter_upwards [survive,long_partner,below.via donation,below.via (below.via empty_iff)]
    with z e n u v a b f m
  apply e ⟨a,(F_info f).2.1⟩
  rintro (l|l|l)
  · exact (v.mp l.2.2).1 m
  · exact (u l.2).2.1 f
  exact n b (F₁_iff.mp l.1).2

theorem pair : ∀ᶠ z in bulk, pattern z → erased (Trade.prev z) := by
  filter_upwards [before.via alternate,before.via late_iff,before.via first_iff,
    before.via (before.via blocked_after),before.via safe_target,before.via starts,next_previous]
    with z b a f m y v e p
  obtain ⟨d,w,h,_⟩ := p
  by_cases t : D (Trade.prev (Trade.prev z))
  · exact (b (a.mpr ⟨d,t⟩) h.1).mpr (mt m (h.2.1 t))
  have q := f.mpr ⟨d,t⟩
  rcases h.2.2 t with g|⟨g,u⟩
  · exact y q g
  exact v q (by rwa [show next (before.go z) = z from e]) g u

end Isolated
end Scene
end
end HP3D.Profile
