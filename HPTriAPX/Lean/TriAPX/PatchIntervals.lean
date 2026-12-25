module
public import TriAPX.PatchTiming

/-! Anchor triples lie in X, G or Y1. Every local disk lies in
the reversed insert in G. These conditions suffice for all six rows. -/
@[expose] public section
namespace TriAPX.Patch
open Slots

namespace Schedule
variable {k : ℕ} (M : Schedule k)

def InGap (a b margin : ℕ) :=
  (M.finish 0 false+margin ≤ a ∧ b+margin ≤ M.b) ∨
  (M.finish 1 false+margin ≤ a ∧ b+margin ≤ M.ar) ∨
  (M.finish 0 true+margin ≤ a ∧ b+margin ≤ M.pr)

theorem free {a b m : ℕ} (h : M.InGap a b m) : M.Free a b m := by
  have := M.over
  have := M.out
  have := M.mid
  have := M.west
  have := M.back
  intro d t
  fin_cases d <;> cases t <;> simp [InGap,finish,start] at h ⊢ <;> omega

end Schedule

namespace Timing
variable {k : ℕ} {S : GuardScale k} (T : Timing S)

def offset := T.clock.finish 1 false + S.K.toNat + (Three.sweep T.W).path.len.toNat + 1

theorem offset_eq : (T.offset : ℤ) =
    (T.clock.finish 1 false : ℤ) + S.K + (Three.sweep T.W).path.len + 1 := by
  have := (Three.sweep T.W).path.nonneg
  have := S.ample.1
  unfold offset
  omega

theorem remaining : (T.clock.ar : ℤ) = (T.offset : ℤ) + T.insert + S.K := by
  have g : (T.clock.ar : ℤ) - T.clock.finish 1 false =
      S.K+((Three.sweep T.W).path.len+1+T.insert)+S.K := (T.gap.read k).2.2.2.1
  rw [T.offset_eq]
  omega

theorem internal {l r : ℕ} (u : T.offset ≤ l) (v : r ≤ T.offset+T.insert) :
    T.clock.finish 1 false+2 ≤ l ∧ r+2 ≤ T.clock.ar := by
  have := T.offset_eq
  have := T.remaining
  have := S.ample.1
  have := (Three.sweep T.W).path.nonneg
  omega

variable {α : Type} {D : DiskLabels} {C : D.Catalog} (L : DiskLabels.Layout C α)

structure Fits : Prop where
  clock : T.clock.s = L.outer.s
  high : ∀ z, 88 < L.outer.tag z
  anchors : ∀ z, T.clock.InGap (L.outer.pos z) (L.outer.pos z+4*L.outer.tag z+6) 2
  disks : ∀ x, T.offset ≤ L.start x ∧ L.start x+(C.text x).s ≤ T.offset+T.insert

namespace Fits
variable {L T} (h : T.Fits L)

include h in
theorem space : T.clock.Space L where
  clock := h.clock
  high := h.high
  anchors z := T.clock.free (h.anchors z)
  disks x := by
    obtain ⟨u,v⟩ := h.disks x
    have := T.internal u v
    exact T.clock.free (.inr (.inl (by omega)))

end Fits
end Timing
end TriAPX.Patch
