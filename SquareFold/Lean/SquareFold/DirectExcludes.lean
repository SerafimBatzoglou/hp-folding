module

public import SquareFold.DirectSupply

/-! Inspect the actual reading at the two actual long counts. -/
@[expose] public section
namespace SquareFold.Middle.Direct
variable {m N L W b a q I G : ℤ}

theorem excludes
    (h : W ≤ m → Deep m (runCeiling m W (N-a) (L-b)+1) (j m N L (2*W-1) b a) q I G)
    (lim : 12*j m N L (2*W-1) b a ≤ 529)
    (cap : q ≤ surplusCap (j m N L (2*W-1) b a)/2)
    (supply : Supply m N L W b a q I)
    (ok : plain m N L W b a = true) : False := by
  rcases Bool.or_eq_true_iff.mp ok with bad|all
  · exact (of_decide_eq_true bad).not_ge lim
  obtain ⟨size,rows⟩ := Bool.and_eq_true_iff.mp all
  obtain ⟨mw,hm⟩ := of_decide_eq_true size
  have d := h mw
  have nn := d.low
  have high := d.high
  have half := d.half
  have ordinary := d.ordinary
  have depth := d.depth
  have top := d.necessary
  have maxG := d.available
  rcases Bool.or_eq_true_iff.mp (between rows (by omega) cap) with bad|cells
  · rcases of_decide_eq_true bad with small|⟨big,small⟩
    · omega
    have := d.linear big
    omega
  obtain ⟨l,r,left,right,eq,safe⟩ := supply mw hm
  have check := between (between cells left (by omega)) right (by omega)
  rcases Bool.or_eq_true_iff.mp check with bad|fail
  · have bad' := of_decide_eq_true bad
    let M := runCeiling m W (N-a) (L-b)
    let J := j m N L (2*W-1) b a
    let R := min (24*q-3*J-6*I) (48*q-3*J-12*(m-M)-18*I)
    let B := if M < m-2*q+I then min R (16*q-2*J-4*I) else R
    have safeG : 2*G ≤ B := by
      have le : 2*G ≤ R := by unfold R J M; omega
      unfold B
      split
      · rename_i enough
        exact le_min le (by have := d.several (by unfold M at enough; omega); unfold J; omega)
      exact le
    rw [← eq] at bad'
    change B < q^2-3*q ∨ (7 ≤ q ∧
      (B+6*I < q^2+q ∨ 4*(B+6*I) < 4*(q^2+q)+(3*q-20)*(q-2*I))) at bad'
    rcases bad' with small|⟨big,small⟩
    · omega
    have := d.linear big
    have := d.mixed big
    omega
  exact Bool.noConfusion (safe.symm.trans fail)

theorem interior (ok : outer m N L W = true) (ord : b ≤ a)
    (xl : N ≤ 2*a) (xh : a ≤ N) (yl : L ≤ 2*b) (yh : b ≤ L)
    (h : W ≤ m → Deep m (runCeiling m W (N-a) (L-b)+1) (j m N L (2*W-1) b a) q I G)
    (lim : 12*j m N L (2*W-1) b a ≤ 529)
    (cap : q ≤ surplusCap (j m N L (2*W-1) b a)/2)
    (supply : Supply m N L W b a q I) :
    b < a ∧ b < W := by
  have row := between (between ok (by omega) yh) (by omega) xh
  exact of_decide_eq_true ((Bool.or_eq_true_iff.mp row).resolve_right (excludes h lim cap supply))

end SquareFold.Middle.Direct
