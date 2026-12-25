module

public import HP3D.ReturnMean

/-! Every payment used in the six-layer bids, including the zero-availability endpoint. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


def accept (t : ℕ × ℕ × ℕ) := pass t.1 t.2.1 t.2.2

set_option maxHeartbeats 3000000

private theorem chunk0 : ((menu.drop 0).take 4).all accept = true := by decide +kernel
private theorem chunk1 : ((menu.drop 4).take 4).all accept = true := by decide +kernel
private theorem chunk2 : ((menu.drop 8).take 4).all accept = true := by decide +kernel
private theorem chunk3 : ((menu.drop 12).take 4).all accept = true := by decide +kernel
private theorem chunk4 : ((menu.drop 16).take 4).all accept = true := by decide +kernel
private theorem chunk5 : ((menu.drop 20).take 4).all accept = true := by decide +kernel
private theorem chunk6 : ((menu.drop 24).take 4).all accept = true := by decide +kernel
private theorem chunk7 : ((menu.drop 28).take 4).all accept = true := by decide +kernel
private theorem chunk8 : ((menu.drop 32).take 4).all accept = true := by decide +kernel
private theorem chunk9 : ((menu.drop 36).take 4).all accept = true := by decide +kernel
private theorem chunk10 : ((menu.drop 40).take 4).all accept = true := by decide +kernel

theorem checked : menu.all accept = true := by
  change (((menu.drop 0).take 4) ++
    ((menu.drop 4).take 4) ++
    ((menu.drop 8).take 4) ++
    ((menu.drop 12).take 4) ++
    ((menu.drop 16).take 4) ++
    ((menu.drop 20).take 4) ++
    ((menu.drop 24).take 4) ++
    ((menu.drop 28).take 4) ++
    ((menu.drop 32).take 4) ++
    ((menu.drop 36).take 4) ++
    ((menu.drop 40).take 4)).all accept = true
  simp only [List.all_append,chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,Bool.and_true]

set_option maxRecDepth 6000 in
theorem eligible {lo v w : ℕ} (h : (lo,v,w) ∈ menu) : pass lo v w = true := by
  have t : accept (lo,v,w) = true := List.all_eq_true.mp checked (lo,v,w) h
  unfold accept at t
  exact t

theorem guarantee {lo v w : ℕ} (h : (lo,v,w) ∈ menu) (k : ℕ) (hk : 0 < k)
    (plus hh : Bool) :
    (v*k+w*hh.toNat)*3000^14 ≤ mean lo (pay k plus hh)*1000000 :=
  pass_spec (eligible h) k hk plus hh

end HP3D.Profile.Runs.Returns
