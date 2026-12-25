module
public import TriAPX.WalkTest

/-! Run each program solely on its branch of the test. In particular
there is no need to extend a fold algorithm to non-folds. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula
variable {U V R : Type} {k : U → R} {x : U → Tape}

theorem Check.fork {p : U → Prop} {y : U → Tape} (h : Check k x p)
    (yes : Fast (fun u : {v // p v} => k u.val) (fun u => x u.val) (fun u => y u.val))
    (no : Fast (fun u : {v // ¬p v} => k u.val) (fun u => x u.val) (fun u => y u.val)) :
    Fast k x y := by
  obtain ⟨b,t,e⟩ := h
  exact Fast.branch t (yes.pull fun u : {v // b v = true} => ⟨u.val,(e _).mp u.property⟩)
    (no.pull fun u : {v // b v = false} => ⟨u.val,fun z => Bool.eq_false_iff.mp u.property ((e _).mpr z)⟩)

theorem Positions.pull {w : U → Word} {p : ∀ u, Idx (w u) → Site}
    (h : Positions k x p) {f : V → U} {z : V → Tape}
    (src : Fast (fun v => k (f v)) z (fun v => x (f v))) :
    Positions (fun v => k (f v)) z (fun v => p (f v)) :=
  fun W g s j t => h W (f ∘ g) s j (t.trans (src.pull g))

theorem Positions.get {w : U → Word} {p : ∀ u, Idx (w u) → Site}
    (h : Positions k x p) (i : ∀ u, Idx (w u)) (d : Count k x (fun u => (i u).val)) :
    Location k x (fun u => p u (i u)) := h U id x i (.refl _ _) d

end TriAPX.Program

namespace TriAPX.Binary
open CubicHP.BinarySource CubicHP.Machine CubicHP.Machine.Stack Program Finset
open CubicHP.Amplify
variable {U V R : Type} {k : U → R} {x : U → Tape} {y : U → Candidate} {n : U → ℕ} {w : U → Word}

theorem passesTime (h : Fast k x (fun u => binary (y u)))
    (a : Count k x (fun u => (w u).length)) :
    Check k x (fun u => passes (w u) (y u)) := by
  apply (filledTime h a.pred).and
  apply Check.all (fun u => Numbering.fin (w u).length) _ a
  intro W f z i src idx
  have t := (pathTime (w := w) h).pull src
  have l := t.get i idx
  have size := Pins.count_from a src
  apply Check.all (fun u => Numbering.fin (w (f u)).length) _ size
  intro S g d j b c
  have r := (t.pull b).get j c
  have v := l.pull b
  have m := Pins.count_from idx b
  exact ((v.eq r).imp ((Check.eq m c).iff (fun _ => Fin.ext_iff.symm))).and
    ((Check.eq m.succ c).imp (v.adj r))

theorem decodeTime (h : Fast k x (fun u => binary (y u)))
    (a : Count k x (fun u => (w u).length)) :
    Check k x (fun u => ∃ f, decode (w u) (y u) = some f) :=
  (passesTime h a).iff fun _ => accepts

theorem coordsTime (h : Fast k x (fun u => binary (y u)))
    {f : ∀ u, Fold (w u)} (e : ∀ u, decode (w u) (y u) = some (f u)) :
    Positions k x (fun u => (f u).pos) := by
  have a : (fun u => (f u).pos) = fun u => path (w u) (y u) := funext fun u => (info (e u)).2
  rw [a]
  exact pathTime h

end TriAPX.Binary
