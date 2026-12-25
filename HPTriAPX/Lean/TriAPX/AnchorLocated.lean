module
public import TriAPX.AnchorTime

/-! Discharge the decoder's Wall.Located premises using the actual
full-word marker blocks. Contact endpoints need only be in the banks. -/
@[expose] public section
namespace TriAPX.Patch
open Slots Triples
variable {k : ℕ} {α : Type} [Fintype α] {B : Triples α}

theorem Schedule.Placed.contains {M : Schedule k} (U : M.Placed B) (d : Fin 3) (v : Bool)
    (t : ℕ) (h : (U.row d v).segment.contains t) : M.contains U.I.lo.val d v t := by
  unfold Schedule.contains
  rw [←(U.times d v).1,←(U.times d v).2]
  exact h

namespace Anchors.Insert.Located
variable {S : GuardScale k} {A : Anchors S} {I : A.Insert} (V : I.Located B)
  (Y : I.M.Placed B) (align : V.J.lo = Y.I.lo)

theorem extent {a : A.Key} {t : Bool} {j : Idx B.word} (h : j ∈ block B.word (V.J.mark (a,t))) :
    V.J.lo.val + I.text.pos (a,t) ≤ j.val ∧
      j.val ≤ V.J.lo.val + (I.text.pos (a,t)+4*A.tag a+6) := by
  have g := V.J.extent h
  rw [Insert.read,V.forward,ite_eq_right (by decide)] at g
  have u : I.text.tag (a,t) = A.tag a := rfl
  rw [u] at g
  omega

include align

theorem interior (f : Bool) {i : ℕ} (g : i < A.n f) {j : Idx B.word}
    (h : j ∈ block B.word (V.atIndex f false i)) :
    Y.three.frame.B.front.hi < j.val ∧ j.val < Y.three.frame.A.rear.lo := by
  rw [V.at_eq f false i g] at h
  have u := V.extent h
  rw [align] at u
  let a : A.Key := ⟨f,⟨i,g⟩⟩
  change Y.I.lo.val+I.inner a ≤ j.val ∧ j.val ≤ Y.I.lo.val+I.edge a at u
  change (Y.row 1 false).hi.val < j.val ∧ j.val < (Y.row 0 true).lo.val
  rw [(Y.times 1 false).2,(Y.times 0 true).1]
  have v := I.margins a
  have e (M : Schedule k) : M.start 0 true = M.ar := rfl
  rw [e]
  omega

theorem located (R : Roof B.word k) (unit : R.unit 2 = Y.three.frame)
    (patch : R.patch = Y.three.P.pair) (f : Bool) : (V.wall f).Located R S.E S.R where
  zone _ h := A.target_at f h
  spaced _ u _ v ne := A.spacing f u v ne
  inner i g j h := by
    rw [unit]
    exact V.interior Y align f g h
  timed i g j h a ar b z u v q p := by
    rw [unit] at u v q
    rw [patch] at p
    have l := Y.contains 0 false _ u
    have r := Y.contains 0 true _ v
    have m := Y.contains 1 false _ q
    have t := Y.contains 2 true _ p
    change i < A.n f at g
    change j ∈ block B.word (V.atIndex f true i) at h
    rw [V.at_eq f true i g] at h
    have w := V.extent h
    rw [align] at w
    change Y.I.lo.val+A.start I.data.s ⟨f,⟨i,g⟩⟩ ≤ j.val ∧
      j.val ≤ Y.I.lo.val+A.last I.data.s ⟨f,⟨i,g⟩⟩ at w
    cases f
    · exact A.rear_time I.data.s ⟨i,g⟩ w.1 w.2 r t
    exact A.front_time I.data.s ⟨i,g⟩ w.1 w.2 l r m t

end Anchors.Insert.Located
end TriAPX.Patch
