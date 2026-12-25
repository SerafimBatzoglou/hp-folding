module

public import FccHP.OrbitRun

/-! A round machine only receives the current table. An index in the specification carries no information on the tape unless explicitly encoded. -/
@[expose] public section
namespace FccHP.Orbit
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

variable {X : Type} {src : X → Data}

structure Plan {X : Type} (src : X → Data) where
  rounds : X → ℕ
  data : X → ℕ → Data
  count : Polynomial ℕ
  space : Polynomial ℕ
  timeBound : ∀ x, rounds x ≤ count.eval (src x).length
  size : ∀ x i, i < rounds x → (data x i).length ≤ space.eval (src x).length

namespace Plan

variable (P : Plan src)

abbrev Point := (x : X) × Fin (P.rounds x)

def first (x : X) := frame (P.data x) (P.rounds x) 0

def before (z : P.Point) := P.data z.1 z.2.val

def after (z : P.Point) := frame (P.data z.1) (P.rounds z.1) (z.2.val+1)

def last (x : X) := P.data x (P.rounds x)

abbrev Start := TM0ComputableInPolyTime src id P.first

abbrev Round := TM0ComputableInPolyTime P.before id P.after

noncomputable def cost (p : P.Round) :=
  P.count * (p.time.comp P.space + Polynomial.C 3) + Polynomial.C 2

theorem execute (p : P.Round) (x : X) :
    MachineOutputsInTime (loop p.toTM0ComputableAux) (tapeSymbols (P.first x))
      (tapeSymbols (P.last x)) ((P.cost p).eval (src x).length) := by
  let t := p.time.eval (P.space.eval (src x).length)
  have h (i : ℕ) (e : i < P.rounds x) :
      MachineOutputsInTime p.M (tapeSymbols (P.data x i))
        (tapeSymbols (frame (P.data x) (P.rounds x) (i+1))) t := by
    obtain ⟨q,k,b,w,z⟩ := p.outputsFun ⟨x,⟨i,e⟩⟩
    exact ⟨q,k,b.trans (FccHP.Machine.increasing p.time (P.size x i e)),w,z⟩
  obtain ⟨q,k,b,w,z⟩ := run p.toTM0ComputableAux (P.data x) h
  refine ⟨q,k,b.trans ?_,w,z⟩
  simp only [cost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (P.timeBound x)) _

noncomputable def machine (a : P.Start) (p : P.Round) :
    TM0ComputableInPolyTime src id P.last where
  toTM0ComputableAux := a.toTM0ComputableAux.comp (control p.toTM0ComputableAux)
  time := P.cost p + 1 + a.time
  outputsFun x := by
    simp only [Polynomial.eval_add,Polynomial.eval_one]
    exact machineOutputsInTime_comp (a.outputsFun x) (P.execute p x)

end Plan
end FccHP.Orbit
