module

public import FccHP.StreamLoose
public import FccHP.EffectiveMain

/-! A machine witness requires total running-time guarantees and exact agreement on the source domain. -/
@[expose] public section
namespace FccHP.Stream
open Scan Format Machine NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i j n : ℕ} {σ τ υ : Store} {f : ℕ → ℕ} {p : Program}

open NPComplete.CookLevin Threshold

variable {P : Source.Problem} (A : Source.Algorithm P) {R : ℚ} (v : 1 < R)

structure Realization where
  word : Data → Data
  recover : Data × Data → Data
  encoder : TM0ComputableInPolyTime id id word
  decoder : TM0ComputableInPolyTime pair id recover
  same : ∀ u, P.valid u → word u = A.instanceMap v u ∧
    ∀ a, recover (u,a) = A.solutionMap v u a

noncomputable def baseline (q : (A.b:ℚ) ≤ R) : Realization A v where
  word := fun _ => hpph
  recover := fun z => A.solve z.1
  encoder := fixed.unary
  decoder := first.machine.comp A.runtime
  same _ h := ⟨(loose A v q h []).1.symm,fun a => (loose A v q h a).2.symm⟩

theorem easy (q : (A.b:ℚ) ≤ R) :
    ∃ (w : Data → Data) (g : Data × Data → Data),
      Nonempty (TM0ComputableInPolyTime id id w) ∧
      Nonempty (TM0ComputableInPolyTime pair id g) ∧
      ∀ u, P.valid u → w u = A.instanceMap v u ∧
        ∀ a, g (u,a) = A.solutionMap v u a ∧ P.good u (g (u,a)) R := by
  let d := baseline A v q
  refine ⟨d.word,d.recover,⟨d.encoder⟩,⟨d.decoder⟩,?_⟩
  intro u h
  refine ⟨(d.same _ h).1,?_⟩
  intro a
  refine ⟨(d.same _ h).2 a,?_⟩
  obtain ⟨k,p,hk⟩ := A.baseline u h
  exact ⟨k,p,fun y z c => monotone P.mode q (hk y z c)⟩

end FccHP.Stream
