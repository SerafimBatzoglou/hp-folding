module

public import FccHP.StreamBudget

/-! Compiler for string functions specified by a bounded-sum length and an expression for each output bit. -/
@[expose] public section
namespace FccHP.Stream
open Scan Format Machine NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i j n : ℕ} {σ τ υ : Store} {f : ℕ → ℕ} {p : Program}

open NPComplete.CookLevin

structure Spec (f : Data × Data → Data) where
  x : Term
  y : Term
  left : 6+width x < 100
  right : 9+width y < 100
  len : ∀ u a, answer x u a = (f (u,a)).length
  atBit : ∀ u a i, i < (f (u,a)).length → bit y u a i = cell (f (u,a)) i

namespace Spec
variable {g : Data × Data → Data} (d : Spec g)

noncomputable def driver :=
  pairPreludeDecider (fun u : Data => u) (fun _ _ => False) (program d.x d.y) 0
    (fun n => (cost d.x d.y).eval n) (cost d.x d.y) (fun _ => le_rfl) (program_free _ _)
    (fun u a => (program_ok d.x d.y d.left d.right u a).1)
    (by intro u a
        change (program d.x d.y).eval (input u a) 0 = 1 ↔ False
        rw [(program_ok d.x d.y d.left d.right u a).2.1.base]
        decide)

theorem out (z : Data × Data) :
    let τ := (pairPreludeProg.seq (program d.x d.y)).eval (bitInputStore (pair z))
    τ 0 = 100 ∧ τ 1 = (Finish.frame (g z)).length ∧
    (∀ i, (h : i < (Finish.frame (g z)).length) →
      τ (100+i) = if (Finish.frame (g z))[i] then 1 else 0) ∧
    (Finish.frame (g z)).length ≤ (cost d.x d.y).eval (pair z).length := by
  rw [eval_seq]
  obtain ⟨_,p,b⟩ := program_ok d.x d.y d.left d.right z.1 z.2
  rw [d.len] at p b
  refine ⟨p.base,p.len.trans (Finish.length _).symm,?_,by rw [Finish.length]; exact b⟩
  intro i h
  refine (p.bits i (h.trans_eq (Finish.length _))).trans ?_
  exact (frame_eq _ (d.atBit z.1 z.2) h).trans (cell_read _ _ h)

noncomputable def machine : TM0ComputableInPolyTime pair id g :=
  Finish.raw (TM0ComputableInPolyTime.of_forwardBitProducer
    (eb := Finish.frame ∘ id) (f := g) d.driver 100 (cost d.x d.y)
    (fun z => (d.out z).1) (fun z => (d.out z).2.1) (fun z => (d.out z).2.2.1)
    (fun z => (d.out z).2.2.2) (fun z => Finish.ends (g z))
    (fun z => by simp [Finish.length]))

end Spec

end FccHP.Stream
