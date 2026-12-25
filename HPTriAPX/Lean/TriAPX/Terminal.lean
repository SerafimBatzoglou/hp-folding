module
public import TriAPX.LocalMetric

/-! A shortcut from either terminal to a boundary point. Both
terminals see the entire disk at distance strictly below 3R. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {f : Fold w} {P : ContactPair f}

theorem ContactPair.entry (P : ContactPair f) : f.pos P.a.1 ∈ P.circuit.rim := by
  rw [P.rim_eq]
  exact mem_image_of_mem _ (mem_union_left _ (mem_Icc.mpr
    ⟨le_rfl,Fin.le_def.mpr P.start.le⟩))

namespace LocalUnit
variable {U : LocalUnit w} {E R : ℤ}

def bypass (U : LocalUnit w) (P : ContactPair f) :=
  (P.a.1.val - U.lo.val) + 1 + (U.hi.val - P.a.2.val)

namespace Captured
variable (h : U.Captured P) (sz : U.Sized E R)
include h sz

theorem short : (U.bypass P : ℤ) ≤ E ∧
    gauge (f.pos U.hi-f.pos U.lo) ≤ U.bypass P := by
  obtain ⟨l,r,k⟩ := h.limits sz
  have a := f.distance (Fin.le_def.mp l)
  have b := f.distance (Fin.le_def.mp r)
  have c := gauge_dir (((f.mem_contacts (i := P.a.1) (j := P.a.2)).mp P.ha).2.2.1)
  have := gauge_triangle (f.pos P.a.2) (f.pos P.a.1) (f.pos U.lo)
  have := gauge_triangle (f.pos U.hi) (f.pos P.a.2) (f.pos U.lo)
  rw [Fin.le_def] at l r
  unfold bypass
  omega

theorem reach {t : Idx w} (endpt : t = U.lo ∨ t = U.hi) :
    ∃ a ∈ P.circuit.rim, gauge (a-f.pos t) ≤ E := by
  obtain ⟨l,r,k⟩ := h.limits sz
  have a := f.distance (Fin.le_def.mp l)
  have b := f.distance (Fin.le_def.mp r)
  rw [Fin.le_def] at l r
  rcases endpt with rfl|rfl
  · exact ⟨_,P.entry,by omega⟩
  exact ⟨_,P.exit,by rw [gauge_flip]; omega⟩

theorem near_terminal (cap : Isolated w) {t : Idx w} (endpt : t = U.lo ∨ t = U.hi)
    {z : Site} (hz : z ∈ P.circuit.disk) : gauge (z-f.pos t) < 3*R := by
  have bound := (h.shape cap sz).2
  obtain ⟨a,ha,le⟩ := h.reach sz endpt
  have u := mem_ball.mp (bound (P.circuit.rim_subset ha))
  have v := mem_ball.mp (bound hz)
  rw [gauge_flip] at u
  have := gauge_triangle z (P.circuit.readCenter R) a
  have := gauge_triangle z a (f.pos t)
  have := (Scale.of_size sz.minimum sz.large).sizes
  omega

end Captured
end LocalUnit
end TriAPX
