module

public import HP3D.CompactRateBilinear

/-! Certify one symmetric pattern-pair price by an integer graph comparison. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Rate
open HP3D.Profile.Compact.Scan
open HP3D.Profile.Compact.Pattern
open HP3D.Wide AuditRow
def balance (k n s : ℕ) (iso : Bool) (b : Raw) (H : Rows) (i j : ℕ) :=
  let u := (bilinear k n H i j 15).plus (bilinear k n H j i 15)
  let val := (s:ℤ)*(entry i 0*pay iso b i j + entry j 0*pay iso b j i)
  (AuditRow.scale 2 u).minus (AuditRow.scale val (variableAt k n 0))

def claim (iso : Bool) (b : Raw) (H : Kernel) (i j : Fin 67) :=
  contract (routes iso) (Pattern.average (mapping iso) (pattern j)) (coeffs b i)+
  contract (routes iso) (Pattern.average (mapping iso) (pattern i)) (coeffs b j)
    ≤ cross 15 H (pattern i) (pattern j)+cross 15 H (pattern j) (pattern i)

theorem certify {k n s m : ℕ} {z : ℕ → ℝ} {d : Vector.Matrix} {a : ℕ → Dual.Form}
    {H : Rows} {b : Raw} {iso : Bool} {i j : Fin 67} {u : Ticket}
    (p : 0 < s) (e : AuditRow.Ready z m d a)
    (h : AuditRow.test k n m d a u (balance k n s iso b H i.val j.val)) :
    claim iso b (realize s H z) i j := by
  let val := (s:ℤ)*(entry i.val 0*pay iso b i.val j.val + entry j.val 0*pay iso b j.val i.val)
  have x := (((bilinear_valid (k:=k) (n:=n) p H z i j).add
    (bilinear_valid p H z j i)).mul 2).sub ((AuditRow.single 0).mul val)
  have v := AuditRow.transfer e x h
  dsimp only [val] at v
  rw [e.mass,Int.cast_ofNat,Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_mul,
    pay_real,pay_real] at v
  have y : (0:ℝ) < 2*(s:ℝ)*1000000000000*Scan.count i*Scan.count j :=
    mul_pos (mul_pos (by positivity) (count_pos i)) (count_pos j)
  unfold claim
  apply le_of_mul_le_mul_left _ y
  unfold Scan.count at *
  linarith only [v]

end Rate
end
end HP3D.Profile.Compact
