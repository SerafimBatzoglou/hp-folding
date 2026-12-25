module
public import TriAPX.GuardScale

/-! Obtain the full forced-disk conclusion for either of the two
ordinary insertions in the binary word. -/
@[expose] public section
namespace TriAPX.Slots.GuardScale
variable {k : ℕ} {α : Type} [Fintype α] {S : GuardScale k} {B : Triples α} {back : Bool}

structure Located {β : Type} (D : Triples β) (B : Triples α) (back : Bool) where
  I : D.Insert B
  forward : I.rev = false
  only : ∀ z, base back < B.tag z → B.tag z ≤ base back+32 → ∃ a, z = I.key a

abbrev Occurrence (S : GuardScale k) (B : Triples α) (back : Bool) :=
  Located (S.unit back).frameText B back

namespace Occurrence
variable (O : S.Occurrence B back)

def ordinary : Ordinary B k :=
  ⟨35600,S.unit back,base back,S.labels back,O.I,O.forward,O.only⟩

def frame := O.ordinary.frame

theorem extent : O.I.lo.val ≤ O.frame.start ∧ O.frame.start ≤ O.frame.finish ∧
    O.frame.finish ≤ O.I.hi.val := by
  unfold frame
  rw [O.ordinary.ends.1,O.ordinary.ends.2.1]
  refine ⟨(O.ordinary.span_bounds 1).1,?_,(O.ordinary.span_bounds 7).2.2⟩
  have := O.ordinary.span_bounds 1
  have := O.ordinary.span_bounds 7
  have := O.ordinary.ordered (show (1 : Fin 8) < 7 by decide)
  omega

theorem sized : O.frame.Sized S.E S.R := by
  obtain ⟨a,b,c⟩ := S.scales
  refine ⟨a,b,?_,?_⟩
  · have p : (O.frame.perimeter : ℤ) ≤ 6*S.R+S.charge := O.ordinary.perimeter
    have := S.ample
    have := S.reserve
    omega
  have v : 3*S.R^2-4*S.R ≤ (O.frame.volume : ℤ) := O.ordinary.mass
  have := S.ample
  have := mul_le_mul_of_nonneg_right (show 4 ≤ S.E by omega) (show 0 ≤ S.R by omega)
  omega

theorem cost : O.frame.A.cost O.I.lo.val + O.I.hi.val - O.frame.A.rear.lo ≤ S.charge := by
  have p : O.frame.A.cost O.I.lo.val + O.I.hi.val - O.frame.A.rear.lo ≤
      8*(k : ℤ)*spanBudget k 35600 + 5*S.K := O.ordinary.bypass
  have := S.ample.1
  unfold charge
  omega

theorem forced {f : Fold B.word} (small : 22*deficit f < k) :
    ∃ P : ContactPair f, O.frame.Captured P ∧ O.frame.payload.image f.pos ⊆ P.circuit.openSites ∧
      ball (P.circuit.center S.R) (S.R-10000*ceilRoot (S.E*S.R)) ⊆ P.circuit.openSites ∧
      P.circuit.disk ⊆ ball (P.circuit.center S.R) (S.R+16*ceilRoot (S.E*S.R)) ∧
      ∃ W : Stops P.circuit S.R (ceilRoot (S.E*S.R)),
        ∀ i (a b : ℕ), central 1 100 (W.gap i) a → central 1 100 (W.gap i) b →
          gauge (W.sample i b - (W.sample i a + scaleSite ((b : ℤ)-a) (W.side i))) < 5*S.E :=
  O.frame.forced_disk B.spelling.isolated B.spelling.odd B.spelling.tailed small O.sized

end Occurrence

def alone (S : GuardScale k) (back : Bool) :
    S.Occurrence (S.unit back).frameText back :=
  ⟨Triples.selfInsert _,rfl,fun z _ _ => ⟨z,rfl⟩⟩

end TriAPX.Slots.GuardScale
