module
public import TriAPX.Overlay

/-! Add the patch table around the anchor triples and the scheduled
local disks, leaving their times and orientations unchanged. -/
@[expose] public section
namespace TriAPX.Patch.Schedule
open Slots Triples
variable {k : ℕ} {D : DiskLabels} {C : D.Catalog} {α : Type} {M : Schedule k}
  {L : DiskLabels.Layout C α}

def Free (M : Schedule k) (a b margin : ℕ) :=
  ∀ d t, b+margin ≤ M.start d t ∨ M.finish d t+margin ≤ a

structure Space (M : Schedule k) (L : DiskLabels.Layout C α) : Prop where
  clock : M.s = L.outer.s
  high : ∀ z, 88 < L.outer.tag z
  anchors : ∀ z, M.Free (L.outer.pos z) (L.outer.pos z+4*L.outer.tag z+6) 2
  disks : ∀ x, M.Free (L.start x) (L.start x+(C.text x).s) 0

namespace Space
variable (H : M.Space L)

include H in
theorem overlay : M.table.Overlay L.outer := by
  refine ⟨H.clock,?_⟩
  rintro ⟨⟨d,i⟩,u⟩ b
  have g := H.anchors b d (side d u)
  have := M.range d (side d u) i
  simp only [table]
  omega

def layout : DiskLabels.Layout C (Id k ⊕ α) where
  outer := H.overlay.mix
  paired := H.overlay.paired M.paired L.paired
  low := by
    rintro ⟨a|b,t⟩
    · exact (M.palette (a,t)).2.trans (Nat.le_add_right _ _)
    exact L.low (b,t)
  start := L.start
  rev := L.rev
  fits x := (L.fits x).trans H.clock.ge
  clear := by
    rintro ⟨⟨d,i⟩|b,t⟩ x
    · have g := H.disks x d (side d t)
      have := M.range d (side d t) i
      change M.atRow d (side d t) i+4*(text d k).tag i+6 < L.start x ∨
        L.start x+(C.text x).s < M.atRow d (side d t) i
      omega
    exact L.clear (b,t) x
  disjoint := L.disjoint
  ordered := L.ordered

theorem above (z) : 64 < H.layout.outer.tag z := by
  rcases z with ⟨a|b,t⟩
  · exact (M.palette (a,t)).1
  exact lt_trans (by decide : 64 < 88) (H.high (b,t))

def copy : M.table.Insert H.layout.host :=
  H.overlay.first.into H.layout.inlay.copy rfl

theorem select (z) (small : H.layout.host.tag z ≤ 88) : ∃ a, z = H.copy.key a := by
  rcases z with ⟨(a|b)|⟨x,i⟩,t⟩
  · exact ⟨(a,t),rfl⟩
  · exact ((H.high (b,t)).not_ge small).elim
  change (D.refUnit x.1 x.2.val (C.large x.1 x.2)).slideText.tag (i,t) ≤ 88 at small
  rw [D.label_at] at small
  have h := (D.limits x.1 x.2.val i).1
  unfold DiskLabels.base at h
  simp only at small
  omega

end Space
end TriAPX.Patch.Schedule
