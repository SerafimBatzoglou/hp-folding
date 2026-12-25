module

public import HP3D.LiftedGraph

/-! All eleven quantities entering the affine offers are measured on the very same compressed graph. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

namespace Batch

namespace Quotient
open Mask

def observe (t : ℕ → ℝ) : Stats :=
  ⟨t 2,t 3,t 1,t 4,t 5,t 6,t 7,t 8,t 23,t 300,t 301⟩

theorem rates (L : Limit) : observe (z L) = L.stats := by
  obtain ⟨_,x₁,g,r,v,y,s⟩ := base L
  have c (j : ℕ) (q : j ≠ 8) : z L j = History.freq L (fun e => feature j (image e)) := by
    rw [integrate]; simp only [charge,q,ite_false,lift]
  simp only [observe,Limit.stats,x₁,g,r,v,y,s,c 5 (by decide),c 6 (by decide),
    c 23 (by decide),c 300 (by decide),c 301 (by decide),(common _).three,(common _).four,
    (common _).gap,(common _).group,(common _).longRun]
  unfold History.quadruple History.triple History.longer History.isolated History.fourth
    History.begins
  simp only [Bool.and_assoc]

end Quotient

end Batch
end Local
end
end HP3D.Profile
