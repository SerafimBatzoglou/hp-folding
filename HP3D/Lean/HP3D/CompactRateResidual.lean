module

public import HP3D.CompactRateRows
public import HP3D.CompactPatternRestore
public import HP3D.CompactPatternTable

/-! Integer prices for individual scan patterns after removal of their common directions. -/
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
def rem (iso : Bool) (r j : ℕ) : ℤ :=
  2*entry r j - inner (magnitude iso r) (fun a => direction iso a j) (routes iso)

def residue (iso : Bool) (r : Fin 67) :=
  residual (routes iso) (mapping iso) (basis iso) (pattern r)

theorem rem_real (iso : Bool) (r : Fin 67) (j : ℕ) :
    (rem iso r.val j:ℝ) = Scan.count r * 2 * residue iso r j := by
  have t := inner_eval (n:=routes iso) (b:=fun a => direction iso a j)
    (y:=fun a => basis iso a j) (Y:=1) (fun i _ => mag_real iso r i)
    (fun i _ => (one_mul _).symm)
  rw [rem,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,t,entry_real]
  unfold residue Pattern.residual
  ring

theorem neutral (r : Fin 67) : residue false r 3 + residue false r 4 = 0 := by
  norm_num [residue,Pattern.residual,routes,basis,direction,Pattern.average,mapping,mapEntry,
    contract,sum_range_succ]
  ring

theorem restore_individual {L : Kernel} {e : Offers}
    (h : Individual (routes false) (mapping false) (basis false) L e) (D : Kernel) :
    Individual (routes false) (mapping false) (basis false) (restored D L) e := by
  intro i v r
  refine (h i v r).trans_eq ?_
  change contract 15 (residue false r) (L i) =
    contract 15 (residue false r) (restored D L i)
  simp only [contract,restored,mul_add,sum_add_distrib]
  have u := congrArg (fun x => x * (10*D i 10)) (neutral r)
  rw [eq_comm,add_eq_left]
  norm_num [sum_range_succ]
  linarith only [u]

end Rate
end
end HP3D.Profile.Compact
