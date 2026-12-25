module

public import CubicHP.TipChoice

/-! Polynomial evaluation of the two turns. Close the complete
double construction and its use in the mixed candidate. -/
@[expose] public section
namespace CubicHP.Ratio
open CubicHP.Machine.Stack
namespace Cost
open Double.Tip Weave
open Elastic (Arc Trace Segment climb plan)

variable {U : Type} {x : U → Bits} {h j : U → ℕ} {t : U → Double.Clock} {z : Site}

theorem Num.tipShift (l : Num x j) (u : Bool) (p : Site) :
    Location x (fun w => shiftZ u p (j w)) := by
  cases u
  · exact .xyz (.const _ (X p)) (.const _ (Y p)) ((Signed.const _ (Z p)).sub l.signed)
  exact .xyz (.const _ (X p)) (.const _ (Y p)) ((Signed.const _ (Z p)).add l.signed)

theorem Num.tipArc (a : Num x h) (l : Num x j) (e : Arc) :
    Location x (fun w => Double.Tip.arc e (h w) (j w)) :=
  (l.cmp a).loc (l.tipShift (positive e) e.p)
    (Num.tipShift (((Num.lit _ 2).mul a).succ.sub l) (positive e) e.q)

def Painting (z : Site) (x : U → Bits) (c : U → Trace) :=
  ∀ (j : U → ℕ), Num x j → Location x (fun w => paint z (c w) (j w))

theorem Painting.cons {c : U → Trace} (b : Painting z x c) (a : Num x h) (e : Arc) :
    Painting z x (fun w => (e,h w)::c w) := by
  intro j l
  have r := ((Num.lit _ 2).mul a).succ
  simp only [paint]
  exact (l.lt r).loc (a.tipArc l e) (b _ (l.sub r))

theorem Painting.prepend {c : U → Trace} (b : Painting z x c) (a : Num x h) (s : Segment) :
    Painting z x (fun w => climb s (h w) ++ c w) := by
  induction s with
  | nil => exact b
  | cons e s ih =>
    have q : Num x (fun w => if e.kind = .fixed then 0 else h w) := by
      by_cases u : e.kind = .fixed
      · simp only [ite_eq_left u]; exact Num.lit _ 0
      simp only [ite_eq_right u]; exact a
    exact ih.cons q e

theorem tipTrace (u : ∀ i, Num x (fun w => t w i)) (i : ℕ) (r : Elastic.Route) :
    Painting z x (fun w => plan (t w) i r) := by
  induction r generalizing i with
  | nil =>
    intro j _
    exact .const _ z
  | cons s r ih =>
    have a := Num.div (((u (i+1)).sub (u i)).sub (Num.lit _ s.length)) (Num.lit _ 2)
    exact (ih (i+1)).prepend a s


end Cost
namespace Double.Tip
open Cost

theorem Row.fast (r : Row) : Fast r.draw := by
  intro U x a b i p q l o
  cases o
  · exact tipTrace (z := dest false) p 0 r.front _ l
  exact tipTrace (z := dest true) (t := fun w => r.thin (b w))
    (fun i => q (r.index i)) 0 r.rear _ l

theorem solve_fast : Fast solve := by
  intro U x a b i p q l o
  have run (r : Row) := @Row.fast r U x a b i p q l o
  have w := Cost.Num.cmp ((q 3).add (Num.lit _ 4)) (q 4)
  unfold solve choose
  simp only [apply_ite Row.draw,ite_apply]
  exact ((p 2).cmp ((p 1).add (Num.lit _ 2))).loc
    (w.loc (run row1) (((q 2).cmp ((q 1).add (Num.lit _ 2))).loc (run row2) (run row3)))
    ((Cost.Num.cmp ((q 0).add (Num.lit _ 8)) (q 3)).loc (run row7)
      (w.loc (run row4) (((p 1).cmp ((p 0).add (Num.lit _ 2))).loc (run row5) (run row6))))

theorem solved : normalized := ⟨solve,solve_fast,solve_good⟩

end Double.Tip

theorem doubles_solved : Double.Solved := Double.Tip.solved.solved.interior.solved

theorem mixed_solved : MixedWalk :=
  ((family_templates singles_solved doubles_solved).programs mixed_timing).active.inputs.compile.realize

theorem circular_suffices (circular : CircularWalk) : Target :=
  walks_suffice mixed_solved circular

end CubicHP.Ratio
