module
public import TriAPX.AnchorDamage

/-! The insert clock runs backwards in the complete host.
Use exact marker intervals to track arbitrary selected contacts. -/
@[expose] public section
namespace TriAPX.Patch.Anchors.Insert.Located
open Slots Triples
variable {k : ℕ} {S : GuardScale k} {A : Anchors S} {I : A.Insert}
  {α : Type} [Fintype α] {B : Triples α} (V : I.Located B)

def zero := V.J.lo.val + I.T.offset + I.data.s

theorem read {f : Bool} {i : ℕ} (g : i < A.n f) {j : Idx B.word}
    (h : j ∈ block B.word ((V.wall f).copy i)) :
    (I.data.pos ⟨f,⟨i,g⟩⟩ : ℤ)+3 ≤ (V.zero : ℤ)-j.val ∧
    (V.zero : ℤ)-j.val ≤ (I.data.pos ⟨f,⟨i,g⟩⟩ : ℤ)+4*markLabel A.n f i+3 := by
  change j ∈ block B.word (V.atIndex f false i) at h
  rw [V.at_eq f false i g] at h
  let a : A.Key := ⟨f,⟨i,g⟩⟩
  have t := V.J.extent h
  rw [Insert.read,V.forward,ite_eq_right (by decide)] at t
  change (I.inner a : ℤ)+3 ≤ (j.val : ℤ)-V.J.lo.val ∧
    (j.val : ℤ)-V.J.lo.val ≤ (I.inner a : ℤ)+4*A.tag a+3 at t
  have u := I.data.stop a
  change (I.data.pos a : ℤ)+3 ≤ (V.zero : ℤ)-j.val ∧
    (V.zero : ℤ)-j.val ≤ (I.data.pos a : ℤ)+4*A.tag a+3
  simp only [zero,inner,mirror,←I.label] at t ⊢
  omega

end TriAPX.Patch.Anchors.Insert.Located
