module

public import SquareFold.CornerScan

/-! The rectangle in the two short populations may contain
nonphysical points. Both separate minima still give lower bounds. -/
@[expose] public section
namespace SquareFold.Middle

theorem leastOver_le {a b j : ℤ} {p : ℤ → ℤ} (lo : a ≤ j) (hi : j ≤ b) :
    leastOver a b p ≤ p j := by
  unfold leastOver
  have h := leastTo_le (g := fun i => p (a+i)) (n := (b-a).toNat)
    (j := j-a) (by omega) (by omega)
  simpa only [show a+(j-a)=j by omega] using h

private theorem endpoint_min {v t T : ℤ} (pos : 0 ≤ t) (hi : t ≤ T) :
    min 0 (v*T) ≤ v*t := by
  rcases le_total 0 v with h|h
  · exact (min_le_left _ _).trans (mul_nonneg h pos)
  exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hi h)

theorem corner_min {a b c d C D : ℤ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (lc : c ≤ C) (ld : d ≤ D) :
    cornerMin a b C D ≤ a*c+b*d+2*c*d := by
  have bottom := endpoint_min (v := a) hc lc
  have top := endpoint_min (v := a+2*D) hc lc
  have side := endpoint_min (v := b+2*c) hd ld
  have lo : cornerMin a b C D ≤ a*c := (min_le_left _ _).trans bottom
  have hi : cornerMin a b C D ≤ a*c+b*D+2*c*D := by
    unfold cornerMin
    rw [show a*C+b*D+2*C*D=b*D+(a+2*D)*C by ring,
        show a*c+b*D+2*c*D=b*D+(a+2*D)*c by ring]
    omega
  rcases le_total 0 ((b+2*c)*D) with h|h
  · rw [min_eq_left h] at side
    linarith only [lo,side]
  rw [min_eq_right h] at side
  linarith only [hi,side]

namespace Matrix
variable {q : ℤ} (p : Matrix q)

theorem corner_bill :
    cornerBill q (p.A+p.n) (p.B+p.m) p.n p.m p.f p.g ≤ p.credit := by
  let l := p.A+p.n
  let r := p.B+p.m
  let I := p.c+p.i
  let J := p.d+p.j
  have c : p.c ≤ min r I := le_min p.forceY (le_add_of_nonneg_right p.hi)
  have d : p.d ≤ min l J := le_min p.forceX (le_add_of_nonneg_right p.hj)
  have a := corner_min (a := r-J-2) (b := l-I-1) p.hc p.hd c d
  have b := corner_min (a := r-J-1) (b := l-I-2) p.hc p.hd c d
  have i : p.i ≤ p.z+p.singles := by unfold singles; omega
  have j : p.j ≤ p.z+p.singles := by unfold singles; omega
  have k := p.charge_full
  unfold product second at k
  have x : q-2*p.f-p.A = I := by have := p.sizeX; unfold I; omega
  have y : q-2*p.g-p.B = J := by have := p.sizeY; unfold J; omega
  unfold cornerBill
  simp only [add_sub_cancel_right,x,y]
  rw [add_max]
  unfold l r I J at *
  exact max_le (by linarith only [a,i,k]) (by linarith only [b,j,k])

end Matrix
end SquareFold.Middle
