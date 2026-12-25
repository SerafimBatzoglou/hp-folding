module

public import HP3D.StripOffsets

/-! Two computable contact counts. A panel counts its own extras and the padded bar. A join counts contacts between extras on the two panels. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour
noncomputable section

theorem rise_twice (z t : ℤ) (A : Finset Site) :
    (rise z).carry ((rise t).carry A) = (rise (z+t)).carry A := by
  have e : (rise z).atSite ∘ (rise t).atSite = (rise (z+t)).atSite := by
    funext a
    simp [rise,Frame.atSite,← add_assoc,← site_add,
      show pt 0 0 z + pt 0 0 t = pt 0 0 (z+t) by apply extCell <;> simp]
  rw [Frame.carry,Frame.carry,image_image,e,Frame.carry]

namespace Panel

def meter (p : Panel) :=
  11*p.n + forward p.E p.E + touched (offset p.E) (barMask p.n)

def across (p q : Panel) := forward p.E (q.E <<< (429*p.n))

theorem meter_le (p : Panel) : 2*p.meter ≤ p.price := by
  have a := touched_le p.E p.E
  have b := (touched_le ..).trans (links_mono (raised p.E) (bar_inside p.n))
  rw [Frame.count] at b
  unfold touched at a
  unfold meter price mass
  rw [show Lower.volume (marks p.E) = links (marks p.E) (marks p.E) from rfl]
  omega

theorem across_le (p q : Panel) (z : ℤ) :
    p.across q ≤ links (p.more z) (q.more (z+p.n)) := by
  have a := touched_le p.E (q.E <<< (429*p.n))
  rw [levels_shift] at a
  rw [more,more,← rise_twice,Frame.count]
  exact (Nat.le_add_right ..).trans a

theorem front_at (p : Panel) (z : ℤ) (g : p.x ≤ 16) (h : p.E.testBit p.start) :
    site (pt p.x 0 z) ∈ p.more z := by
  apply mem_image.mpr
  exact ⟨_,at_mark.mpr h,by rw [atSite,← Frame.coord,start,pin_point g,rise_pt]; simp⟩

end Panel

end
end Detour

end HP3D.Profile.Runs.Strip
