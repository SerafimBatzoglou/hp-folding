module
public import TriAPX.Charge

/-! Compute the center certified in Section 3 directly from the
vertices. The decoder does not need to enumerate enclosed sites. -/
@[expose] public section
namespace TriAPX
open Finset

theorem span.low {X : Finset Site} {g : Site → ℤ} {l r : ℤ} (h : span X g l r)
    (ne : X.Nonempty) : (X.image g).min' (ne.image g) = l := by
  obtain ⟨z,hz,eq⟩ := h.2.1
  apply le_antisymm
  · exact (min'_le _ _ (mem_image_of_mem _ hz)).trans eq.le
  obtain ⟨y,hy,m⟩ := mem_image.mp (min'_mem (X.image g) (ne.image g))
  exact (h.1 y hy).1.trans m.le

namespace Circuit
variable (C : Circuit)

def readCenter (R : ℤ) : Site :=
  ((C.rim.image Prod.fst).min' (C.nonempty.image _) + R,
    (C.rim.image Prod.snd).min' (C.nonempty.image _) + R)

theorem read_center (R : ℤ) : C.readCenter R = C.center R := by
  rw [readCenter,C.tight.horizontal.low C.nonempty,C.tight.vertical.low C.nonempty]
  rfl

theorem read_shape {E R d : ℤ} (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) :
    ball (C.readCenter R) (R-10000*d) ⊆ C.openSites ∧
    C.disk ⊆ ball (C.readCenter R) (R+16*d) := by
  rw [C.read_center]
  obtain ⟨inner,outer,W,_⟩ := C.shape s per mass
  exact ⟨fun _ m => mem_sdiff.mpr ⟨inner m,fun x =>
    disjoint_left.mp (W.inner_clear s per) x m⟩,outer⟩

end Circuit
end TriAPX
