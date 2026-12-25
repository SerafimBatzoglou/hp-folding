module

public import SquareHP.Shuttle

/-! The length between consecutive visit columns is even and linear
    in m times the lattice scale. Three sweeps and both turns suffice. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable {A : Instance} {i : ℕ}

theorem home_range (m : i ∈ A.objects) :
    99*A.s.unitZ < A.homeY i ∧ A.homeY i < 100*A.s.unitZ ∧ A.homeY i%2 = 0 := by
  have := A.s.even_levels (A.s.visitAt i)
  have := A.s.pass_position (A.visit_bound m)
  have := A.s.slack_gap
  have l : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  unfold homeY
  omega

private theorem three_sweeps {z y w : ℤ} {m a b c : ℕ}
    (h : 0 < z) (l : 99*z < y ∧ y < 100*z ∧ y%2 = 0)
    (r : 99*z < w ∧ w < 100*z ∧ w%2 = 0)
    (ea : a%2 = 0) (eb : b%2 = 0) (ec : c%2 = 0)
    (ba : (a:ℤ) ≤ 1200*((m:ℤ)+1)*z) (bb : (b:ℤ) ≤ 1200*((m:ℤ)+1)*z)
    (bc : (c:ℤ) ≤ 1200*((m:ℤ)+1)*z) :
    (a+((800*z+(w-y)).toNat+b)+c)%2 = 0 ∧
    ((a+((800*z+(w-y)).toNat+b)+c:ℕ):ℤ) ≤ 4500*((m:ℤ)+1)*z := by
  have := mul_nonneg (Int.natCast_nonneg m) h.le
  constructor
  · omega
  rw [mul_assoc,add_mul,one_mul] at ba bb bc ⊢
  omega

theorem Assignment.shuttle_cost (P : A.Assignment) (m : i ∈ A.objects)
    (n : i+1 ∈ A.objects) :
    P.shuttleLength i % 2 = 0 ∧
    (P.shuttleLength i:ℤ) ≤ 4500*((A.s.m:ℤ)+1)*A.s.unitZ := by
  obtain ⟨t,u,_,_,_⟩ := A.pass_pair m
  obtain ⟨_,a,b⟩ := (P.visit_sweeps m).2
  obtain ⟨_,c,d⟩ := (P.return_sweep t u).1
  obtain ⟨_,e,f⟩ := (P.visit_sweeps n).1
  have g : 2*(A.gateL-A.turnL+A.turnR-A.gateR) = 800*A.s.unitZ := by
    unfold gateL gateR turnL turnR
    omega
  unfold shuttleLength loopLength
  rw [g]
  exact three_sweeps A.fixed.scale.pos (home_range m) (home_range n) a c e b d f

end SquareHP.Rails.Instance
