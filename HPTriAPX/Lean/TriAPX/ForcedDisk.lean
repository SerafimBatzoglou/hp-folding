module
public import TriAPX.Frame

/-! From the binary word and a score guarantee to quantitative
geometry on a circuit selected from the actual contact scan. -/
@[expose] public section
namespace TriAPX
open Finset

theorem Approx.guard_budget {w : Word} {f : Fold w} {a b k : ℕ} (h : Approx f a b)
    (cap : Isolated w) (witness : Fold w)
    (room : 22*(b*deficit witness + a*(4*(hs w).card)) < b*k) :
    22 * deficit f < k := by
  have t := (Nat.mul_le_mul_left 22 (h.budget cap witness)).trans_lt room
  rw [←Nat.mul_assoc,Nat.mul_comm 22 b,Nat.mul_assoc] at t
  exact Nat.lt_of_mul_lt_mul_left t

namespace Frame
variable {w : Word} {k s : ℕ} {f : Fold w} (U : Frame w k) {E R : ℤ}

structure Sized (E R : ℤ) : Prop where
  minimum : 10 ≤ E
  large : 10^18*E ≤ R
  short : (U.perimeter : ℤ) ≤ 6*R+E
  full : 3*R^2-E*R ≤ (U.volume : ℤ)

theorem Captured.metric {U : Frame w k} {P : ContactPair f} (h : U.Captured P)
    (sz : U.Sized E R) :
    (P.circuit.len : ℤ) ≤ 6*R+E ∧ 3*R^2-E*R ≤ (P.circuit.disk.card : ℤ) := by
  have t : U.volume ≤ P.circuit.disk.card :=
    h.large.trans (card_le_card sdiff_subset)
  exact ⟨(Int.ofNat_le.mpr h.short).trans sz.short,sz.full.trans (Int.ofNat_le.mpr t)⟩

/-- All structural assumptions are properties of the word, the marked
intervals and their sizes. The fold enters only through its deficit. -/
theorem forced_disk (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s)
    (small : 22 * deficit f < k) (sz : U.Sized E R) :
    ∃ P : ContactPair f, U.Captured P ∧ U.payload.image f.pos ⊆ P.circuit.openSites ∧
      ball (P.circuit.center R) (R-10000*ceilRoot (E*R)) ⊆ P.circuit.openSites ∧
      P.circuit.disk ⊆ ball (P.circuit.center R) (R+16*ceilRoot (E*R)) ∧
      ∃ W : Stops P.circuit R (ceilRoot (E*R)),
        ∀ i (a b : ℕ), central 1 100 (W.gap i) a → central 1 100 (W.gap i) b →
          gauge (W.sample i b - (W.sample i a + scaleSite ((b : ℤ)-a) (W.side i))) < 5*E := by
  obtain ⟨P,h⟩ := U.capture cap odd tail small
  obtain ⟨per,mass⟩ := h.metric sz
  have scale := Scale.of_size sz.minimum sz.large
  obtain ⟨inner,outer,W,_⟩ := P.circuit.shape scale per mass
  refine ⟨P,h,h.holds,?_,outer,W,fun i _ _ => W.register scale per mass i⟩
  intro z hz
  exact mem_sdiff.mpr ⟨inner hz,fun m => disjoint_left.mp (W.inner_clear scale per) m hz⟩

end Frame
end TriAPX
