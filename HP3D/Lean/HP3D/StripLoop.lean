module

public import HP3D.StripWallet
public import HP3D.StripSixMasks

/-! Uniformly funded transitions using the incoming interface of the previous row. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Train
open Detour.Library.Dense

def inletOK (i j n : ℕ) : Bool :=
  decide (j < 1490 ∧ ((face i).y=0 ∧ (face j).x=0 ∨
    2 ≤ (face i).y ∧ (face i).y ≤ 3 ∧ 2 ≤ (face j).x ∧ (face j).x ≤ 3) ∧
    (face j).x ≤ (face i).y ∧ n ≤ 256 ∧ n ≤ (face i).across (face j))

theorem inlet_paid {i j n : ℕ} (h : inletOK i j n) (b : Bool) :
    wallet i b j (200*(n:ℤ)) := by
  rw [inletOK,decide_eq_true_eq] at h
  obtain ⟨a,z,r,u,v⟩ := h
  exact ⟨a,by unfold Bend.allowed; omega,by omega,n,u,v,rfl⟩

def rowOK (i j n k t p : ℕ) : Bool :=
  inletOK i j n && Six.supported j k t &&
    decide (k ≤ 27 ∧ (face j).meter ≤ 128 ∧ p ≤ (face j).meter+n)

theorem row_paid {i j n k t p M Z : ℕ} {f : Flags} (b x : Bool)
    (g : rowOK i j n k t p) (l : f.length=k) (v : Six.fits t f) (s : 384 ≤ M) :
    Fund M Z (wallet i b) (wallet j false) (f++[x]) (200*(p:ℤ)) := by
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨a,h⟩,u,q,y⟩ := g
  have e := a
  rw [inletOK,decide_eq_true_eq] at e
  have z : plainCost [x]=0 := by simp [plainCost]
  exact wallet_move (inlet_paid a b) e.1 (Six.support h l v) (by omega)
    (by omega) (by simp) (by simp) (by simp) (by omega)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem short_loop : rowOK 804 72 17 10 30 52 ∧ rowOK 72 804 17 10 15 52 := by
  decide +kernel

theorem long_loop : rowOK 857 134 41 19 0 98 ∧ rowOK 134 857 41 19 0 98 := by
  decide +kernel

end Train

end Detour.Library
end HP3D.Profile.Runs.Strip
