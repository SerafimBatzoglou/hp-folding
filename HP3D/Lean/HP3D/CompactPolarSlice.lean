module

public import HP3D.CompactPolarLine

/-! Compute all six placements of the three factors, retaining repeated variables with multiplicity. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Polar
open HP3D.Wide AuditRow
open Dual (amount)
def pushPair (w m : ℤ) (a b : Dual.Form) (ts : List Pair) :=
  if m = 0 then ts else ⟨w*m,a,b⟩::ts

def slice (i : ℕ) : List Term → List Pair
  | [] => []
  | t::ts =>
    pushPair t.w (coeff i t.a) t.b t.c
      (pushPair t.w (coeff i t.b) t.c t.a
        (pushPair t.w (coeff i t.c) t.a t.b (slice i ts)))

variable {S : Finset ℕ} {z y : ℕ → ℝ}

theorem push_eval (w m : ℤ) (a b : Dual.Form) (ts : List Pair) :
    bilinear S z y (pushPair w m a b ts) =
      (w:ℝ)*m*(inside S z a*amount y b+inside S z b*amount y a)+bilinear S z y ts := by
  unfold pushPair
  split
  · subst m; simp
  simp only [bilinear,Int.cast_mul]

theorem regroup (a : Dual.Form) (w : ℤ) (x : ℝ) :
    ∑ i ∈ S, z i*((w:ℝ)*coeff i a*x) = w*inside S z a*x := by
  simp only [inside,mul_sum,sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem six {d : List ℕ} {ts : List Term} (h : fits d ts) (z : ℕ → ℝ) :
    ∑ i ∈ d.toFinset, z i*bilinear d.toFinset z (liftLast d.toFinset z) (slice i ts) =
      6*eval z ts := by
  induction ts with
  | nil => simp [slice,bilinear,eval]
  | cons t ts ih =>
    simp only [fits,List.all_cons,Bool.and_eq_true] at h
    have a := total (z:=z) (closed h.1.1)
    have b := total (z:=z) (closed h.1.2)
    simp only [slice,push_eval]
    rw [sum_congr rfl (fun i _ => mul_add (z i) _ _),sum_add_distrib,regroup,
      sum_congr rfl (fun i _ => mul_add (z i) _ _),sum_add_distrib,regroup,
      sum_congr rfl (fun i _ => mul_add (z i) _ _),sum_add_distrib,regroup,
      ih h.2,eval]
    simp only [lifted,a,b]
    ring

end Polar
end
end HP3D.Profile.Compact
