module

public import HP3D.DepthPrice

/-! A stronger affine tail for the depth prices. At length 1024 and beyond all the remaining H residues after rounding down can be used as rises. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Depth

theorem lower_member (k m : ℕ) : m/k ∈ floors k m := by
  by_cases h : (m/k)%2 = 1
  · simp [floors,h]
  apply List.mem_cons.mpr
  left
  rw [Nat.mul_comm 2 k,← Nat.div_div_eq_div_mul]
  omega

def raised (n a : ℕ) : Choice := ⟨n,0,0,a,0⟩

theorem rounded {k m : ℕ} (p : 3 ≤ k) (q : k ≤ 20) (l : 1024 ≤ m) :
    raised (m/k) (m%k) ∈ options k m := by
  have pos : 0 < k := by omega
  have big : 50 ≤ m/k := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have short := Nat.mod_lt m pos
  have size : m/k*k + m%k = m := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  apply List.mem_flatMap.mpr
  refine ⟨m/k,lower_member k m,List.mem_filterMap.mpr ⟨0,List.mem_cons_self,?_⟩⟩
  have h : m/k*k-m-0 = 0 := by omega
  have a : min (m-m/k*k) (2*((m/k-2)/2)) = m%k := by omega
  simp [attempt,h,a,raised,show ¬m/k < 2 by omega,size]

theorem raise_credit {t : Key} (h : t ∈ keys) (n a : ℕ) (e : 2 ≤ n) :
    (t.slope:ℤ)*n + t.rise*a ≤ credit t (raised n a) + 131072 := by
  have r := (Key.data h).2.2.2.2.1
  simp [credit,raised,Key.rise,Nat.cast_sub r,show (0:ℕ) ≠ n by omega]
  have q : (2:ℤ)*a-1 ≤ ((2*a-1:ℕ):ℤ) := by omega
  linarith only [q]

def tail (t : Key) (m : ℕ) :=
  t.unit*(m+1-t.k)+t.rise*(t.k-1)-131072

def value (t : Key) (m : ℕ) := if m < 1024 then best t m else tail t m

theorem tail_le {t : Key} {m : ℕ} (h : t ∈ keys) (l : 1024 ≤ m) :
    tail t m ≤ best t m := by
  obtain ⟨p,q,_,_,_,e⟩ := Key.data h
  have j := available (t:=t) (rounded p q l)
  have big : 50 ≤ m/t.k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have u := raise_credit h (m/t.k) (m%t.k) (by omega)
  have b : t.slope*(m/t.k)+t.rise*(m%t.k) ≤ best t m + 131072 := by
    unfold best
    zify
    exact u.trans (by linarith only [j])
  have r := Nat.mod_lt m (show 0 < t.k by omega)
  have c : t.unit*t.k ≤ t.slope := Nat.div_mul_le_self _ _
  have y := Nat.mul_le_mul_right (m/t.k) c
  have x := Nat.mul_le_mul_right (t.k-1-m%t.k) e
  have d : m+1-t.k+(t.k-1-m%t.k) = t.k*(m/t.k) := by
    have := Nat.div_add_mod m t.k
    omega
  have a : t.k-1-m%t.k + m%t.k = t.k-1 := by omega
  have d' := congrArg (t.unit * ·) d
  have a' := congrArg (t.rise * ·) a
  simp only [Nat.mul_add,← Nat.mul_assoc] at d' a'
  unfold tail
  omega

theorem certified (i m : ℕ) : value (key i) m ≤ best (key i) m := by
  rw [value]
  split
  · exact le_rfl
  exact tail_le (member i) (by omega)

theorem unit_bound {t : Key} (h : t ∈ keys) : 131072 ≤ t.unit := by
  exact of_decide_eq_true (List.all_eq_true.mp
    (show keys.all (fun v => decide (131072 ≤ v.unit)) = true by decide +kernel) t h)

theorem increment (i m : ℕ) (l : 1024 ≤ m) :
    value (key i) (m+3) = value (key i) m + 3*(key i).unit := by
  have h := member i
  have a := (Key.data h).2.1
  have e := unit_bound h
  have p : (key i).unit ≤ (key i).unit*(m+1-(key i).k) :=
    Nat.le_mul_of_pos_right _ (by omega)
  rw [value,value,ite_eq_right (by omega),ite_eq_right (by omega)]
  unfold tail
  rw [show m+3+1-(key i).k = (m+1-(key i).k)+3 by omega,Nat.mul_add]
  omega

end Depth

end
end HP3D.Profile.Runs
