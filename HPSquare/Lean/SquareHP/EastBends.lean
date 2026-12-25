module

public import SquareHP.DescentCost

/-! Descending to the east. Transform the lane data and boundary
    inequalities together, before fixing the strip parameters. -/
@[expose] public section
namespace SquareHP.Draw
variable {a b x y z t u h d : ℤ} {n : Costs} {S : Regions}

theorem Fall.east_in (g : Fall (-x) t u d n S) (w : b+4 < x) (edge : b < x-d)
    (hi : t+4 < y) (gap : u < t) (lo : z < u) (radius : 2 ≤ d) :
    ∃ U, Bundle (eastPort b y) (southPort x z)
      (fun r => arrivalCost (-b) (-x) y t u z (4-r)+n (4-r)) U ∧
      ∀ r, r ≤ 4 → ∀ p, U r p →
      (z < p.2 ∨ p = southPort x z r) ∧
      b ≤ p.1 ∧ p.1 ≤ x+d ∧ p.2 ≤ y+2 ∧ (p.1 < x-d → p.2 = y+((r:ℤ)-2)) := by
  have k := g.arrival_bundle (show -x+4 < -b by omega) hi gap lo
  refine ⟨_,k.reflect (fun _ => mirror_west _ _) (fun _ => mirror_south _ _),?_⟩
  rintro r i _ ⟨p,a,rfl⟩
  have e := g.arrival_bounds (show 4-r ≤ 4 by omega) (by omega) hi gap lo radius a
  simp only [southPort,Prod.ext_iff] at e
  simp only [mirrorX,southPort,Prod.ext_iff]
  omega

theorem Fall.east_out (g : Fall (-x) t u d n S) (w : x+4 < a) (edge : x+d < a)
    (hi : t < z) (gap : u < t) (lo : h+4 < u) (radius : 2 ≤ d) :
    ∃ V, Bundle (southPort x z) (eastPort a h)
      (fun r => entryCost (-x) (-a) z t u h (4-r)+n (4-r)) V ∧
      ∀ r, r ≤ 4 → ∀ p, V r p →
      (p.2 < z ∨ p = southPort x z r) ∧
      x-d ≤ p.1 ∧ p.1 ≤ a ∧ h-2 ≤ p.2 ∧ (x+d < p.1 → p.2 = h+((r:ℤ)-2)) := by
  have k := g.entry_bundle (show -a+4 < -x by omega) hi gap lo
  refine ⟨_,k.reflect (fun _ => mirror_south _ _) (fun _ => mirror_west _ _),?_⟩
  rintro r i _ ⟨p,b,rfl⟩
  have e := g.entry_bounds (show 4-r ≤ 4 by omega) (by omega) hi gap lo radius b
  simp only [southPort,Prod.ext_iff] at e
  simp only [mirrorX,southPort,Prod.ext_iff]
  omega

end SquareHP.Draw
