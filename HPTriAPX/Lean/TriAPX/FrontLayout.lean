module
public import TriAPX.FrontInsert

/-! Add the ordinary frames to a third-sector layout, shifting the
entire list of local disk occurrences without changing their order. -/
@[expose] public section
namespace TriAPX.DiskLabels.Layout
open Slots Triples
variable {k : ℕ} {D : DiskLabels} {C : Catalog D} {α : Type} (L : Layout C α)
  (S : GuardScale k)

def addFrames : Layout C (Inlay.Key α Bool (Fin (4*k))) where
  outer := S.joint L.outer
  paired := S.paired L.outer L.paired
  low := by
    rintro ⟨a|⟨b,r⟩,t⟩
    · exact L.low (a,t)
    have h := (S.range b (r,t)).2
    have : GuardScale.base b ≤ 32 := by unfold GuardScale.base; split <;> decide
    change (S.unit b).frameText.tag (r,t) ≤ D.base
    unfold base
    omega
  start x := S.span + L.start x
  rev := L.rev
  fits x := by
    change S.span+L.start x+_ ≤ S.span+L.outer.s
    have := L.fits x
    omega
  clear := by
    rintro ⟨a|⟨b,r⟩,t⟩ x
    · have := L.clear (a,t) x
      change S.span+L.outer.pos (a,t)+4*L.outer.tag (a,t)+6 < S.span+L.start x ∨
        S.span+L.start x+(C.text x).s < S.span+L.outer.pos (a,t)
      omega
    left
    have := S.after b
    have := (S.unit b).frameText.stop (r,t)
    change S.start b+(S.unit b).frameText.pos (r,t)+4*(S.unit b).frameText.tag (r,t)+6 <
      S.span+L.start x
    omega
  disjoint x y ne := by have := L.disjoint x y ne; omega
  ordered h i j lt := by have := L.ordered h i j lt; omega

theorem covered (z) (small : L.host.tag z ≤ 64) : ∃ a, z = L.inlay.copy.key a := by
  rcases z with ⟨a|⟨x,r⟩,t⟩
  · exact ⟨(a,t),rfl⟩
  change (D.refUnit x.1 x.2.val (C.large x.1 x.2)).slideText.tag (r,t) ≤ 64 at small
  rw [D.label_at] at small
  have h := (D.limits x.1 x.2.val r).1
  unfold base at h
  simp only at small
  omega

variable [Fintype α] (high : ∀ a, 64 < L.outer.tag a)

def front : S.Front (L.addFrames S).host :=
  S.front L.outer high (L.addFrames S).inlay.copy rfl (L.addFrames S).covered

theorem crownGap :
    (((L.addFrames S).host.spelling.pad + S.span : ℕ) : ℤ) -
      (L.front S high).second.I.hi.val = 2*S.d := by
  simp only [front,GuardScale.Front.second,GuardScale.front,GuardScale.located,
    Insert.hi,Insert.into,Inlay.copy,Inlay.insert,GuardScale.assemble,GuardScale.span]
  have := S.lengths
  omega

end TriAPX.DiskLabels.Layout
