module

public import FccHP.ProjectCostProjection

/-! Deterministic PTAS-reductions from binary APX problems to one unrestricted FCC HP word. -/
@[expose] public section
namespace FccHP
open NPComplete.CookLevin Threshold
open Format (Data)
open Effective (Fr Names)

/-- Binary optimization problems with a polynomial-time constant-factor algorithm.
The problem specifies whether its natural-valued objective is maximized or minimized. -/
def APX (P : Source.Problem) : Prop := Nonempty (Source.Algorithm P)

/-- Uniform algorithms for the rational factor and its inverse on names for ratios above one. -/
def RatioPair (h inv : ℚ → ℚ) : Prop :=
  (∃ up down : Fr → Fr, Primrec up ∧ Primrec down ∧
    ∀ x R, Names x R → Names (up x) (h R) ∧ Names (down x) (inv R) ∧
      Names (down (up x)) R ∧ Names (up (down x)) R) ∧
  ∀ R, 1 < R → 1 < h R ∧ 1 < inv R ∧ inv (h R) = R ∧ h (inv R) = R ∧
    ∀ q, R < q → h R < h q

/-- The returned witness is feasible on *every* proposal. The last two guarantees
use respectively arbitrary binary certificates and arbitrary geometric folds. -/
def Transfers (P : Source.Problem) (u w : Data) (g : Data → Data)
    (R Q : ℚ) (m n : ℕ) : Prop :=
  w.length ≤ m ∧
  (∀ a, (g a).length ≤ n) ∧
  (∀ a, ∃ z, P.value (u,g a) = some z) ∧
  (∀ a, Format.good w a Q → P.good u (g a) R) ∧
  (∀ f : Fold (Format.word w), (optimum (Format.word w) : ℚ) ≤ Q*f.score →
    P.good u (g (List.ofFn (StepCode.emit _ (StepCode.record f)))) R)

/-- One encoder and one recovery transducer per fixed requested factor.
The machine bounds are total. The length, feasibility and approximation guarantees are for valid source instances. -/
def PTASReduction (P : Source.Problem) : Prop :=
  ∃ h inv : ℚ → ℚ, RatioPair h inv ∧
    ∀ R, 1 < R → ∃ (word : Data → Data) (recover : Data × Data → Data) (p q : Polynomial ℕ),
      Nonempty (TM0ComputableInPolyTime id id word) ∧
      Nonempty (TM0ComputableInPolyTime Machine.pair id recover) ∧
      ∀ u, P.valid u → Transfers P u (word u) (fun a => recover (u,a))
        R (h R) (p.eval u.length) (q.eval u.length)

theorem reduction {P : Source.Problem} (A : Source.Algorithm P) : PTASReduction P := by
  refine ⟨forward A.b A.lower,backward A.b A.lower,?_,?_⟩
  · exact ⟨⟨Effective.up A.b,Effective.down A.b,Effective.effective A.lower⟩,A.factors⟩
  intro R r
  obtain ⟨d⟩ := ProjectCost.realize A r
  refine ⟨d.word,d.recover,A.wordBound R,A.length,⟨d.encoder⟩,⟨d.decoder⟩,?_⟩
  intro u hu
  obtain ⟨hw,hg⟩ := d.same u hu
  rw [hw,funext hg]
  exact A.finite r hu

/-- Unrestricted three-dimensional FCC HP contact maximization is APX-hard. -/
theorem apx_hard : ∀ P : Source.Problem, APX P → PTASReduction P := by
  rintro P ⟨A⟩
  exact reduction A

/-- The binary target and the reduction to it. Every attainable score is preserved
by the step representation in both directions, including for words of length zero. -/
theorem fcc_certified :
    (Nonempty (TM0ComputableInPolyTime Machine.pair Machine.resultCode
      (fun x => Format.check x.1 x.2)) ∧
      InP Machine.pair Machine.feasible ∧
      (∀ u a k, Format.check u a = some k → a.length ≤ 4*u.length ∧ k ≤ 6*u.length) ∧
      ∀ u k, (∃ a, Format.check u a = some k) ↔ ∃ f : Fold (Format.word u), f.score = k) ∧
    ∀ P : Source.Problem, APX P → PTASReduction P :=
  ⟨Machine.fcc,apx_hard⟩

/-- Compose the two reduction machines with one call to a hypothetical target scheme.
No machine for folding is assumed in apx_hard or fcc_certified. -/
theorem ptas_transfer
    (scheme : ∀ Q : ℚ, 1 < Q → ∃ f : Data → Data,
      Nonempty (TM0ComputableInPolyTime id id f) ∧ ∀ w, Format.good w (f w) Q)
    (P : Source.Problem) (a : APX P) (R : ℚ) (r : 1 < R) :
    ∃ g : Data → Data, Nonempty (TM0ComputableInPolyTime id id g) ∧
      ∀ u, P.valid u → P.good u (g u) R := by
  obtain ⟨h,_,q,t⟩ := apx_hard P a
  obtain ⟨w,d,_,_,⟨b⟩,⟨c⟩,e⟩ := t R r
  obtain ⟨f,⟨m⟩,ok⟩ := scheme (h R) (q.2 R r).1
  obtain ⟨p⟩ := Keep.retain (b.comp m)
  exact ⟨fun u => d (u,f (w u)),⟨p.comp c⟩,fun u v => (e u v).2.2.2.1 _ (ok _)⟩

end FccHP
