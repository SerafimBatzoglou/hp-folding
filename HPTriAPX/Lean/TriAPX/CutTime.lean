module
public import TriAPX.MarginTime

/-! Compute every intervening cut by the exact formula matching its
type. Long cuts use the proved sweep and boundary identities. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Slots

structure RackData {U R : Type} (k : U → R) (x : U → Tape) {n : U → ℕ} {T : U → ℤ}
    (A : ∀ u, Outer (n u) (T u)) : Prop where
  size : Count k x n
  pitch : Signed k x T
  radius : Signed k x (fun u => (A u).S.R)
  label : ∀ (W : Type) (f : W → U) (z : W → Tape) (r : ∀ w, Fin (4*n (f w))),
    Fast (fun w => k (f w)) z (fun w => x (f w)) →
    Count (fun w => k (f w)) z (fun w => (r w).val) →
    Count (fun w => k (f w)) z (fun w => (A (f w)).rack.markSize (r w))

namespace RackData
variable {U V R : Type} {k : U → R} {x : U → Tape} {n i : U → ℕ} {T : U → ℤ}
  {A : ∀ u, Outer (n u) (T u)} (h : RackData k x A)
include h

theorem pull {f : V → U} {z : V → Tape}
    (src : Fast (fun w => k (f w)) z (fun w => x (f w))) :
    RackData (fun w => k (f w)) z (fun w => A (f w)) :=
  ⟨Pins.count_from h.size src,h.pitch.pull src,h.radius.pull src,fun W g y r t =>
    h.label W (f ∘ g) y r (t.trans (src.pull g))⟩

theorem span : Signed k x (fun u => spanBudget (n u) (T u)) :=
  ((Signed.const _ _ 1000).mul h.pitch).mul
    (((Signed.const _ _ 8).mul (Signed.nat h.size)).add (.const _ _ 1))

theorem height : Signed k x (fun u => (A u).S.K) :=
  ((Signed.const _ _ 100).mul h.span).congr fun u => (A u).scale.symm

theorem inner : Signed k x (fun u => (A u).inset.path.len) := by
  have a := Visit.axisAt h.pitch ((Count.const _ _ 14).mul h.size).pred
  have b := Visit.axisAt h.pitch ((Count.const _ _ 4).mul h.size)
  have c := ((Signed.const _ _ 3).mul (h.radius.pow 2)).sub ((Signed.const _ _ 4).mul h.radius)
  have d := (Signed.const _ _ 2).mul ((Signed.const _ _ 100).mul h.span)
  exact (((c.add (.const _ _ 3)).add d).sub (a.sub b)).congr fun u => (A u).inner_length.symm

theorem boundary : Signed k x (fun u => (A u).S.boundary.len) := by
  have w := (Visit.axisAt h.pitch ((Count.const _ _ 14).mul h.size)).congr
    (fun u => (A u).width.symm)
  exact ((((Signed.const _ _ 6).mul h.radius).sub w).add
    ((Signed.const _ _ 2).mul h.height)).congr fun u => (A u).S.length.symm

theorem cut (a : Count k x i) (l : ∀ u, 0 < i u) (b : ∀ u, i u < 8*n u) :
    Signed k x (fun u => ((A u).cut (i u) (l u) (b u)).len) := by
  have d := (Visit.depthAt h.size a).mul (((Signed.const _ _ 10).mul h.pitch).add (.const _ _ 2))
  have g := a.eq ((Count.const _ _ 6).mul h.size)
  have e := a.eq ((Count.const _ _ 7).mul h.size)
  apply (Signed.choose g h.inner (Signed.choose e h.boundary d)).congr
  intro u
  simp only [Outer.cut,decide_eq_true_eq]
  split_ifs
  · rfl
  · rfl
  exact (Short.length _ _).symm

end RackData
end TriAPX.Program
