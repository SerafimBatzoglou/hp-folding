module

public import FccHP.GapTransfer

/-! Same word, same decoder for all levels. The approximation
hypothesis compares the score of an arbitrary fold with optimum. -/
@[expose] public section
namespace FccHP.Tripartite
open Seven Coding Alphabet Graded
variable {r n g D : ℕ}

theorem graded_word (G : Tripartite (Fin n) g) (big : Large r)
    (lg : 2^(2*r) ≤ g) (copies : Copies Finset.univ G.vertex D) (bound : D ≤ 36) :
    let P := packets r (height big n)
    let code := Tape.encode big n
    let w := (G.family code).word big.bits_pos
    2^(2*r) ≤ P ∧ P ≤ max (2^(2*r)) n ∧
    w.length ≤ wordCoeff r * (n+g+1)^2 ∧
    ∀ f : Fold w,
      let result := G.decode code big.bits_pos f.coord
      G.Packing result ∧
      ∀ (a b : ℕ), Approx f a b → 2^r*a ≤ 2*b →
        ∀ (e : ℕ), r^(2500+20*e) ≤ 2^r →
          ∀ c, G.Packing c → r^(2500+20*e)*(g-c.size) ≤ 4*g →
            r^(1+e)*(g-result.size) ≤ g := by
  have hg : 0 < g := (Nat.pow_pos (by decide : 0 < 2)).trans_le lg
  obtain ⟨lp,up,len,h,_,dec⟩ := G.reduction_word big hg copies
  refine ⟨lp,up,len,?_⟩
  intro f
  refine ⟨(dec f _ _ (scales big 0).1 (scales big 0).2).1,?_⟩
  intro a b app rat e sk c pack miss
  obtain ⟨_,loss,t,m,z⟩ := dec f _ _ (scales big e).1 (scales big e).2
  have y : Y r e ≤ 2^r := sk
  exact transfer big lg lp bound y miss app.1 ((Nat.mul_le_mul_right _ y).trans rat)
    h (loss a b app c pack) m z

end FccHP.Tripartite
