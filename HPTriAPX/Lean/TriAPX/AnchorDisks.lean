module
public import TriAPX.AnchorPairs

/-! Reflect the disk intervals into the word. Their catalogue indices
already denote final backbone order, so in near-to-far reading the
indices of a level decrease. -/
@[expose] public section
namespace TriAPX.Patch.Anchors.Insert
open Slots
variable {k : ℕ} {S : GuardScale k} {A : Anchors S} {I : A.Insert}
  {D : DiskLabels} {C : D.Catalog}

structure Disks (I : A.Insert) (C : D.Catalog) where
  palette : Code.palette ≤ D.wall
  first : C.Id → ℕ
  facing : C.Id → Bool
  fits : ∀ x, first x + (C.text x).s ≤ I.data.s
  clear : ∀ a x, I.data.pos a+4*I.data.tag a+6 < first x ∨
    first x+(C.text x).s < I.data.pos a
  separate : ∀ x y, x ≠ y → first x+(C.text x).s ≤ first y ∨ first y+(C.text y).s ≤ first x
  ordered : ∀ h (i j : Fin (C.count h)), i.val < j.val →
    first ⟨h,j⟩+(C.text ⟨h,j⟩).s < first ⟨h,i⟩

namespace Disks
variable (U : I.Disks C)

def start (x : C.Id) := I.T.offset+(I.data.s-(U.first x+(C.text x).s))

theorem interval (x : C.Id) :
    I.T.offset ≤ U.start x ∧ U.start x+(C.text x).s ≤ I.T.offset+I.data.s := by
  have := U.fits x
  unfold start
  omega

theorem away (a : A.Key) (x : C.Id) :
    I.edge a < U.start x ∨ U.start x+(C.text x).s < I.inner a := by
  have h := U.clear a x
  have := U.fits x
  have := I.data.stop a
  unfold start edge inner
  simp only [Triples.mirror]
  rw [←I.label]
  omega

theorem walls (a : A.Key) (x : C.Id) :
    A.last I.data.s a < U.start x ∨ U.start x+(C.text x).s < A.start I.data.s a := by
  have t : A.last I.data.s a + 2 ≤ I.M.b ∨ I.M.ar + 2 ≤ A.start I.data.s a :=
    A.outside I.data.s a
  have h := U.interval x
  have g : I.M.finish 1 false+2 ≤ U.start x ∧ U.start x+(C.text x).s+2 ≤ I.M.ar :=
    I.T.internal h.1 h.2
  have low (M : Schedule k) : M.b ≤ M.finish 1 false := Nat.le_add_right _ _
  have := low I.M
  omega

theorem ends (x : C.Id) : U.start x+(C.text x).s ≤ I.M.s := by
  have h := U.interval x
  have g : I.M.finish 1 false+2 ≤ U.start x ∧ U.start x+(C.text x).s+2 ≤ I.M.ar :=
    I.T.internal h.1 h.2
  have upper (M : Schedule k) : M.ar ≤ M.s :=
    (Nat.le_add_right _ _).trans (M.room 0 true)
  have := upper I.M
  omega

def layout : DiskLabels.Layout C A.Key where
  outer := I.text
  paired _ := rfl
  low z := by
    have := U.palette
    have := (A.palette z.1).2
    change A.tag z.1 ≤ 88+2*D.wall
    omega
  start := U.start
  rev x := !(U.facing x)
  fits := U.ends
  clear := by
    rintro ⟨a,t⟩ x
    cases t
    · exact U.away a x
    exact U.walls a x
  disjoint x y ne := by
    have := U.fits x
    have := U.fits y
    have := U.separate x y ne
    unfold start
    omega
  ordered h i j lt := by
    have := U.fits ⟨h,i⟩
    have := U.fits ⟨h,j⟩
    have := U.ordered h i j lt
    unfold start
    omega

theorem valid : I.T.Fits U.layout where
  clock := rfl
  high z := (A.palette z.1).1
  anchors := by
    rintro ⟨⟨f,i⟩,t⟩
    cases t
    · exact .inr (.inl (I.margins ⟨f,i⟩))
    cases f
    · exact .inr (.inr (A.left_edge I.data.s i))
    exact .inl (A.right_edge I.data.s i)
  disks := U.interval

end Disks
end TriAPX.Patch.Anchors.Insert
