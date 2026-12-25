module

public import HP3D.StripLocal
public import HP3D.CompactScanThroughG

/-! A single finite certificate format for all the remaining strip hypotheses. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Train

def Certified (c : Flags → ℤ) :=
  ∃ (M Z K B : ℕ) (A : Offers), K ≤ Z ∧ 11 ≤ M ∧
    (∀ w : Flags, w.length ≤ 4 → ∃ a, A w a ∧ ∀ i r, a i r → r ≤ B) ∧
    (∀ w a, A w a → ∃ p r, a (Bare.index p) r ∧ -(B:ℤ) ≤ r) ∧
    ∀ w a, w.length=4 → A w a → Covers M Z c A K false w (start a)

theorem Certified.verified {F c : Flags → ℤ} (h : Certified c) (l : LocalCharge F c) :
    Verified F := by
  obtain ⟨M,Z,K,B,A,d,m,i,f,r⟩ := h
  exact Schedule.verified (M:=M) (Z:=Z) (K:=K) (B:=B) (A:=A) (c:=c) ⟨d,m,l,i,f,r⟩

theorem eight (s : Certified localSteep) (p : Certified localPlain)
    (a : ∀ i ∈ pending, Certified (Affine.invoice i).localCost) : ThreeQuarters := by
  apply Compact.Scan.after_acdefg (s.verified steep_charge) (p.verified plain_charge)
  intro i h
  have d : (Affine.invoice i).d=200 := by
    simp only [pending,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  exact verified_pays ((a i h).verified (Affine.Invoice.local_charge d))

end Train

end Detour.Library
end HP3D.Profile.Runs.Strip
