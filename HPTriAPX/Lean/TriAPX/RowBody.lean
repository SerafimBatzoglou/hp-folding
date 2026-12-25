module
public import TriAPX.GridFees

/-! Put both compensating stretches around the cell strip. Calculate
the entry times and the entire duration including the future leads. -/
@[expose] public section
namespace TriAPX.Patch
open Dimensions

def Detours.across (D : Detours) : Across D.y D.l D.r where
  path := D.run
  start := D.ends.1
  finish := D.ends.2
  sites h := by
    have := D.beginAt
    have := D.endAt
    have := D.sites h
    omega

theorem Across.middle {y l r u v : ℤ} (X : Across y l r) (Y : Across y r u)
    (Z : Across y u v) {p : Site} {i j : ℤ} (e : i = X.path.len+j)
    (q : 0 ≤ j ∧ j ≤ Y.path.len ∧ Y.path.atTime j = p) :
    0 ≤ i ∧ i ≤ ((X.join Y).join Z).path.len ∧ ((X.join Y).join Z).path.atTime i = p := by
  have w : X.path.len+j ≤ (X.join Y).path.len := add_le_add_right q.2.1 X.path.len
  rw [e,Across.joinLen,Across.first _ _ w,Across.second _ _ q.1]
  exact ⟨add_nonneg X.path.nonneg q.1,w.trans (le_add_of_nonneg_right Z.path.nonneg),q.2.2⟩

namespace Single.Assigned
variable {A : Single} {a : Assignment A.v} {B : A.P.Program A.C} (D : A.Assigned a B)

def left : Across (A.P.height B.r.i) B.r.left 0 := D.choice.before.across
def right : Across (A.P.height B.r.i) A.P.Z B.r.foot := D.choice.after.across

def body : Across (A.P.height B.r.i) B.r.left B.r.foot :=
  (D.left.join (A.strip a B.r)).join D.right

def depth (r : A.P.Lane) := -1-A.P.height r.i

theorem length : depth (A := A) B.r+D.body.path.len+depth (A := A) B.r = B.len := by
  have p := D.choice.compensation
  have q := A.stripLen a B.r
  rw [D.total] at q
  rw [body,Across.joinLen,Across.joinLen]
  change _+(D.choice.before.run.len+(A.strip a B.r).path.len+D.choice.after.run.len)+_ = _
  rw [q,add_right_comm D.choice.before.run.len,p]
  unfold depth Lane.foot Lane.extra Program.len Lane.duration height rowLength
  unfold approachExtra
  ring

def into (i : Fin B.n) :=
  let j := A.cellAt a (D.u i)
  j*A.P.step-A.P.port+(2*j-1)*A.P.lift B.r.i+A.fees a B.r (j-1).toNat

theorem shifted (i : Fin B.n) :
    depth (A := A) B.r+D.choice.before.run.len+D.into i = B.offset i := by
  change -1-A.P.height B.r.i+(0-B.r.left+B.r.extra D.choice.p)+
    (A.cellAt a (D.u i)*A.P.step-A.P.port+
    (2*A.cellAt a (D.u i)-1)*A.P.lift B.r.i+A.fees a B.r (D.index i)) = _
  rw [D.prefixFee,D.cell]
  have h := cell_shift A.P.grid.1 A.P.T B.r.i (A.P.lift B.r.i) B.r.left D.choice.p (B.j i)
  rw [Program.offset,Lane.cell,←h]
  unfold height Lane.extra cellTime
  ring

theorem atDisk (i : Fin B.n) {t : ℤ} (lo : 0 ≤ t) (hi : t ≤ B.width i) :
    let x := B.offset i+t-depth (A := A) B.r
    0 ≤ x ∧ x ≤ D.body.path.len ∧ D.body.path.atTime x = (A.testRun a (D.u i)).atTime t := by
  have v : t ≤ (A.C.text (A.testDisk (D.u i))).s := by rw [D.disk]; exact hi
  have q := A.stripTest a (u := D.u i) (r := B.r) (j := A.cellAt a (D.u i))
    ⟨D.row i,rfl⟩ lo v
  have h : B.offset i+t-depth (A := A) B.r = D.left.path.len+(D.into i+t) := by
    rw [←D.shifted i]
    change _ = D.choice.before.run.len+_
    ring
  dsimp only at q ⊢
  simp only [into] at h
  exact Across.middle D.left (A.strip a B.r) D.right h q

end Single.Assigned
end TriAPX.Patch
