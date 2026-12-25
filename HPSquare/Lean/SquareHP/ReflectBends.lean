module

public import SquareHP.DescentLine

/-! Mirror the two pure movement bundles only. The auxiliary lane
    reversal cancels the reversal of the signed transverse offset
    under reflection, so mark clocks keep their original lane. -/
@[expose] public section
namespace SquareHP.Draw

def mirrorX (p : Site) : Site := (-p.1,p.2)
def mirrored (S : Regions) : Regions := fun r => imageRegions mirrorX S (4-r)

theorem mirror_west (x y : ℤ) {r : ℕ} (i : r ≤ 4) :
    mirrorX (westPort (-x) y (4-r)) = eastPort x y r := by
  simp only [mirrorX,westPort,eastPort,Prod.mk.injEq]
  omega

theorem mirror_south (x y : ℤ) {r : ℕ} (i : r ≤ 4) :
    mirrorX (southPort (-x) y (4-r)) = southPort x y r := by
  simp only [mirrorX,southPort,Prod.mk.injEq]
  exact ⟨by omega,trivial⟩

theorem Bundle.reflect {a b c d : Ports} {n : Costs} {S : Regions} (t : Bundle a b n S)
    (left : ∀ r, r ≤ 4 → mirrorX (a (4-r)) = c r)
    (right : ∀ r, r ≤ 4 → mirrorX (b (4-r)) = d r) :
    Bundle c d (fun r => n (4-r)) (mirrored S) := by
  have inj : Function.Injective mirrorX := by
    intro p q e
    simp only [mirrorX,Prod.mk.injEq] at e
    exact Prod.ext (by omega) e.2
  have step (p q) (e : Adj p q) : Adj (mirrorX p) (mirrorX q) := by
    have := unit_cases e
    apply neighbor
    dsimp only [mirrorX]
    omega
  constructor
  · intro r i
    rw [← left r i,← right r i]
    exact (t.lane (4-r) (by omega)).transform _ inj step (fun p b => ⟨p,b,rfl⟩)
  rintro r i s j _ ⟨p,h,rfl⟩ ⟨q,k,e⟩
  obtain rfl := inj e
  have := t.exclusive (4-r) (by omega) (4-s) (by omega) _ h k
  omega

end SquareHP.Draw
