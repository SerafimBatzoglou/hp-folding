module
public import TriAPX.ReferenceTime

/-! Run the chart computation only when the deficit and all four
gate tests pass. Both failure branches produce false. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

theorem Check.require {U R : Type} {k : U → R} {x : U → Tape} {p q : U → Prop}
    (h : Check k x p) (bad : ∀ u, ¬p u → ¬q u)
    (ok : Check (fun u : {v // p v} => k u.val) (fun u => x u.val) (fun u => q u.val)) :
    Check k x q := by
  classical
  refine ⟨fun u => decide (q u),h.fork ok.run ?_,fun _ => decide_eq_true_iff⟩
  apply (Fast.const _ _ [false]).congr
  intro u
  simp [bad u.val u.property]

theorem failedBit {w : Word} {v : ℕ} (P : Plan w) (X : Variables w v) (f : Fold w)
    (i : Fin v) (bad : ¬(22 * deficit f < P.k ∧ (X.unit i).good f)) :
    ¬P.decode X f i = true := by
  unfold Plan.decode Roof.assignment
  by_cases a : 22 * deficit f < P.k
  · have b : ¬(X.unit i).good f := fun h => bad ⟨a,h⟩
    simp only [Roof.recover,dite_eq_left a,rounding,Variables.read,LocalUnit.decode,
      dite_eq_right b,Option.map_none,Bool.false_eq_true,not_false_eq_true]
  simp only [Roof.recover,dite_eq_right a,Bool.false_eq_true,not_false_eq_true]

theorem measuredBit {w : Word} {v : ℕ} (P : Plan w) (X : Variables w v) (f : Fold w)
    (i : Fin v) (sm : 22 * deficit f < P.k) (ok : (X.unit i).good f) :
    P.decode X f i = true ↔ P.M < 2 *
      (((datum P f sm).read P.E P.R ((X.unit i).unit P.cap f ok) P.M).1-X.column i) := by
  simp only [Plan.decode,Roof.assignment,Roof.recover,dite_eq_left sm,rounding,
    Variables.read,LocalUnit.decode,dite_eq_left ok,Option.map_some,readBit,decide_eq_true_eq]
  rfl

variable {U V R : Type} {k : U → R} {x : U → Tape} {w : U → Word} {f : ∀ u, Fold (w u)} {P : ∀ u, Plan (w u)} {v : U → ℕ} {X : ∀ u, Variables (w u) (v u)}

theorem Reference.bit (h : Reference k x P) (p : Observation k x f)
    (i : ∀ u, Fin (v u)) (q : GateQuery k x (fun u => (X u).unit (i u)))
    (c : Signed k x (fun u => (X u).column (i u))) :
    Check k x (fun u => (P u).decode (X u) (f u) (i u) = true) := by
  have t := Check.lt ((Count.const _ _ 22).mul p.loss) h.guards
  apply (t.and (q.good p)).require (fun u => failedBit (P u) (X u) (f u) (i u))
  let S := {u // 22 * deficit (f u) < (P u).k ∧ ((X u).unit (i u)).good (f u)}
  have src := Fast.refl (fun u : S => k u.val) (fun u => x u.val)
  have r := h.pull (g := Subtype.val) src
  have l := r.read (p.pull (g := Subtype.val) src) (fun u => u.property.1)
    (q.pull (g := Subtype.val) src) (fun u => u.property.2)
  have z := l.hor.sub (c.pull (f := Subtype.val) src)
  exact (r.disk.lt ((Signed.const _ _ 2).mul z)).iff fun u =>
    (measuredBit _ _ _ _ u.property.1 u.property.2).symm

end TriAPX.Program
