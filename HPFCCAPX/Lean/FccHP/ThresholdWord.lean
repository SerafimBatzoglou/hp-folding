module

public import FccHP.GradeWeights

/-! Pack the prefix of thresholds and recover a strict aggregate
error bound in any target level. The graph size is now fixed by
the actual integer copy counts. -/
@[expose] public section
namespace FccHP.Tripartite
open Graded Coding Seven
variable {n D r C J : ℕ} {size : Fin J → ℕ}

theorem threshold_word (big : Large r) (hJ : 0 < J) (pos : ∀ i, 0 < size i)
    (G : Tripartite (Fin n) (total r size))
    (vc : Copies Finset.univ G.vertex D) (bound : D ≤ 36)
    (margin : 4*C < r) (ok : ∀ i < J, r^exponent (i+1) ≤ 2^r) :
    let code := Tape.encode big n
    let w := (G.family code).word big.bits_pos
    w.length ≤ wordCoeff r * (n+total r size+1)^2 ∧
    ∀ f : Fold w,
      let result := G.decode code big.bits_pos f.coord
      G.Packing result ∧
      ∀ (a b : ℕ), Approx f a b → 2^r*a ≤ 2*b →
        ∀ i : Fin J, ∀ c, G.Packing c →
          total r size - c.size ≤ tailMass (mass r size) (i.val+1) →
          C*(total r size-result.size) < copies r size i * size i := by
  obtain ⟨l,m,_⟩ := total_bound big pos hJ
  obtain ⟨len,dec⟩ := G.recoverable_word big (l.trans m) vc bound margin ok
  refine ⟨len,?_⟩
  intro f
  refine ⟨(dec f).1,?_⟩
  intro a b app ratio i c pack miss
  obtain ⟨target,tail⟩ := weights big pos i
  exact (dec f).2 a b app ratio i.val i.isLt c pack
    ((Nat.mul_le_mul_left _ miss).trans tail) _ target

end FccHP.Tripartite
