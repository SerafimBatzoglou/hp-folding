module
public import TriAPX.AnchorDisks

/-! Keep the anchor identifiers in the final host. Neither a guard
nor a local disk occurrence can match an anchor. -/
@[expose] public section
namespace TriAPX.Patch
open Slots Triples

namespace Schedule.Space
variable {k : ℕ} {D : DiskLabels} {C : D.Catalog} {α : Type} {M : Schedule k}
  {L : DiskLabels.Layout C α} (H : M.Space L) (S : GuardScale k)

def anchorCopy : L.outer.Insert (H.full S).host :=
  (H.overlay.second.into H.layout.inlay.copy rfl).into (H.layout.suffix S) rfl

theorem onlyAnchors (z) (lo : 88 < (H.full S).host.tag z) (hi : (H.full S).host.tag z ≤ D.base) :
    ∃ a, z = (H.anchorCopy S).key a := by
  obtain ⟨a,rfl⟩ := H.layout.suffixOnly S z (lt_trans (by decide : 64 < 88) lo)
  change 88 < (H.layout.addFrames S).host.tag _ at lo
  change (H.layout.addFrames S).host.tag _ ≤ _ at hi
  rw [(H.layout.suffix S).tag] at lo hi
  rcases a with ⟨(a|b)|⟨x,i⟩,t⟩
  · exact ((M.palette (a,t)).2.not_gt lo).elim
  · exact ⟨(b,t),rfl⟩
  change (D.refUnit x.1 x.2.val (C.large x.1 x.2)).slideText.tag (i,t) ≤ D.base at hi
  rw [D.label_at] at hi
  exact ((D.limits x.1 x.2.val i).1.not_ge hi).elim

theorem aligned [Fintype α] : (H.anchorCopy S).lo = (H.placed S).I.lo := rfl

end Schedule.Space

namespace Anchors.Insert
variable {k : ℕ} {S : GuardScale k} {A : Anchors S} {I : A.Insert}

structure Exclusive {α β : Type} (R : Triples (β × Bool)) (B : Triples α) where
  J : R.Insert B
  forward : J.rev = false
  only : ∀ z a, B.tag z = R.tag (a,true) → ∃ b t, z = J.key (b,t)

abbrev Located (I : A.Insert) {α : Type} (B : Triples α) := Exclusive I.text B

namespace Disks
variable {D : DiskLabels} {C : D.Catalog} (U : I.Disks C)

def anchors : I.Located U.valid.host where
  J := U.valid.space.anchorCopy S
  forward := rfl
  only z a e := by
    change U.valid.host.tag z = A.tag a at e
    have h := A.palette a
    have : A.tag a ≤ D.base := U.layout.low (a,true)
    obtain ⟨⟨b,t⟩,g⟩ := U.valid.space.onlyAnchors S z (e.symm ▸ h.1) (e.symm ▸ this)
    exact ⟨b,t,g⟩

end Disks
end Anchors.Insert
end TriAPX.Patch
