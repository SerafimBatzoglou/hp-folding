module
public import TriAPX.HostText

/-! The disk inventory is indexed by level and occurrence number.
Radii determine all interval lengths and the labels determine all H letters. -/
@[expose] public section
namespace TriAPX

theorem Slots.Outer.buffered {k : ℕ} {T : ℤ} (A : Slots.Outer k T) :
    A.slideText.Buffered := by
  intro a
  unfold Slots.Outer.slideText
  have h := A.tick_bounds (l := 2*A.S.K) (r := 2*A.S.K)
    (by have := A.S.down; omega) (by have := A.S.down; omega) a
  change 2 ≤ (A.tick _ a).toNat+1 ∧
    (A.tick _ a).toNat+1+4*A.rack.markSize a.1+8 ≤ A.slide.len.toNat
  change _ ∧ _ < A.slide.len at h
  unfold Strip.steps at h
  omega

namespace DiskLabels
open Slots
variable {D : DiskLabels}

structure Catalog (D : DiskLabels) where
  count : Fin D.levels → ℕ
  radius : ∀ h, Fin (count h) → ℤ
  large : ∀ h i, 10^18*D.error ≤ radius h i

namespace Catalog
variable (C : Catalog D)

abbrev Id := Σ h, Fin (C.count h)

def disk (x : C.Id) := D.refUnit x.1 x.2.val (C.large x.1 x.2)
def text (x : C.Id) := (C.disk x).slideText

theorem radius_eq (x : C.Id) : (C.disk x).S.R = C.radius x.1 x.2 :=
  D.ref_radius x.1 x.2.val (C.large x.1 x.2)

theorem rack_eq (x : C.Id) : (C.disk x).rack = D.rack x.1 x.2.val :=
  D.ref_rack x.1 x.2.val (C.large x.1 x.2)

theorem length (x : C.Id) :
    2*(C.radius x.1 x.2)^2 < ((C.text x).s : ℤ) ∧
    ((C.text x).s : ℤ) < 4*(C.radius x.1 x.2)^2 := by
  have e : (C.disk x).S.K = D.K := (C.disk x).scale
  have := C.large x.1 x.2
  have := D.scales
  have w := C.radius_eq x
  have t := (C.disk x).slide_size (by omega)
  rw [w,← (C.disk x).slide_traces.length] at t
  exact t

theorem card : Fintype.card C.Id = ∑ h, C.count h := by
  simp [Id,Fintype.card_sigma]

end Catalog
end DiskLabels
end TriAPX
