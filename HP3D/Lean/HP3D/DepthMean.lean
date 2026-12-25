module

public import HP3D.DepthDensity

/-! The same regularity holds for the full transverse residual. Use the linear identity before taking the limit. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Posts

variable {L : Limit} {j : ℕ} {χ : ℝ} {p : ℕ → ℝ}

theorem invoice_regular (t : Key) {N : Gaps → ℝ} {n : ℝ} {P : Gaps → ℕ → ℝ}
    (a : Regular L N n) (b : ∀ i, Regular L (fun x => P x i) (p i)) :
    Regular L (fun x => invoice t (N x) (P x)) (invoice t n p) := by
  have d (i : ℕ) := a.sub (b i)
  have u := Regular.sum (L:=L) (range (t.k-1))
    (p:=fun i x => N x - P x i) (f:=fun i => n-p i) (fun i _ => d i)
  have c := (d (t.k-1)).sub ((b t.k).mul (1/4))
  have g := ((((c.mul (2*t.lam)).add ((b t.k).mul (15/8*t.μ))).add
    ((d 0).mul (2*t.ν))).add ((d 1).mul (3*t.ξ))).sub
    (a.mul ((t.lam^2+15/16*t.μ^2+t.ν^2+3/2*t.ξ^2)/2))
  have h := (((((a.mul (3*(t.k:ℝ)+1/2)).add (b t.k)).sub
    ((d (t.k-1)).mul 5)).sub (u.mul 6)).sub ((d 0).mul 2)).add g
  let y := t.lam^2+15/16*t.μ^2+t.ν^2+3/2*t.ξ^2
  have r (x : ℝ) : x/2*y=y/2*x := by ring
  unfold y at r
  have f (x : ℝ) : 1/4*x=x/4 := by ring
  simpa only [invoice,Key.across,Key.bonus,r,f] using h

def expected (j : ℕ) (a : Gaps) :=
  invoice (key j) (stream j a).length (densityCount (stream j a))

theorem Rates.mean (h : Rates L j χ p) :
    Regular L (expected j) (χ*invoice (key j) 1 p) := by
  rw [← invoice_mul,mul_one]
  exact invoice_regular _ (P:=fun a => densityCount (stream j a)) h.width h.level

theorem Rates.paid (h : Rates L j χ p) :
    χ*invoice (key j) 1 p ≤ χ*totalEdges (key j).k p :=
  mul_le_mul_of_nonneg_left (suffices_edges (Key.data (member j)).1
    (fun i => (h.prob i).2) h.mono) h.pos.le

end

end HP3D.Profile.Runs.Depth
