module

public import CubicHP.ElasticProof
public import CubicHP.ClimbTime

/-! Compile a fixed route at arbitrary polynomially accessible
time stamps. This includes clocks outside the geometric hypotheses. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open CubicHP.Machine.Stack Elastic Weave

variable {U : Type} {x : U → Bits} {h j : U → ℕ} {t : U → Clock}

theorem Num.strand (a : Num x h) (l : Num x j) (r : Ray) :
    Location x (fun w => r.point (h w) (j w)) := by
  obtain ⟨p,k⟩ := r
  have u := Num.div l (Num.lit _ 2)
  have v := Num.div l.succ (Num.lit _ 2)
  have up := Location.xyz ((Signed.const x (X p)).sub u.signed) ((Signed.const x (Y p)).add v.signed) (Signed.const _ (Z p))
  have dn := Location.xyz ((Signed.const x (X p)).sub v.signed) ((Signed.const x (Y p)).add u.signed) (Signed.const _ (Z p))
  cases k
  · exact .const x p
  · exact .xyz (.const _ (X p)) (.const _ (Y p)) ((Signed.const _ (Z p)).sub l.signed)
  · exact up
  · exact dn
  exact (l.eq a).loc up dn

theorem Num.arc (a : Num x h) (l : Num x j) (e : Arc) :
    Location x (fun w => e.draw (h w) (j w)) :=
  (l.cmp a).loc (a.strand l e.a) (a.strand (((Num.lit _ 2).mul a).succ.sub l) e.b)

def TraceTime (x : U → Bits) (c : U → Trace) :=
  ∀ (j : U → ℕ), Num x j → Location x (fun w => paint (c w) (j w))

theorem TraceTime.cons {c : U → Trace} (b : TraceTime x c) (a : Num x h) (e : Arc) :
    TraceTime x (fun w => (e,h w)::c w) := by
  intro j l
  have r := ((Num.lit _ 2).mul a).succ
  simp only [paint]
  exact (l.lt r).loc (a.arc l e) (b _ (l.sub r))

theorem TraceTime.prepend {c : U → Trace} (b : TraceTime x c) (a : Num x h) (s : Segment) :
    TraceTime x (fun w => climb s (h w) ++ c w) := by
  induction s with
  | nil => exact b
  | cons e s ih =>
    have q : Num x (fun w => if e.kind = .fixed then 0 else h w) := by
      by_cases u : e.kind = .fixed
      · simp only [ite_eq_left u]; exact Num.lit _ 0
      simp only [ite_eq_right u]; exact a
    exact ih.cons q e

theorem traceTime (u : ∀ i, Num x (fun w => t w i)) (i : ℕ) (r : Elastic.Route) :
    TraceTime x (fun w => plan (t w) i r) := by
  induction r generalizing i with
  | nil =>
    intro j _
    exact .const _ (1,1,0)
  | cons s r ih =>
    have a := Num.div (((u (i+1)).sub (u i)).sub (Num.lit _ s.length)) (Num.lit _ 2)
    exact (ih (i+1)).prepend a s

theorem elastic (r : Elastic.Route) (u : ∀ i, Num x (fun w => t w i)) (l : Num x j) :
    Location x (fun w => Elastic.draw r (t w) (j w)) :=
  traceTime u 0 r _ l

end CubicHP.Ratio.Cost
