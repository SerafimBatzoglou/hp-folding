module

public import FccHP.SourceObjective

/-! One compiler for all witnesses. It uses a fixed polynomial time limit even for shorter actual inputs. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

abbrev Eval := Data × Data → Option ℕ
abbrev Evaluator (f : Eval) := TM0ComputableInPolyTime Machine.pair write f

def limit (u : Data) (k : ℕ) := 2*u.length+1+k

namespace Compiler

variable {f : Eval} (tm : Evaluator f) {d : ℕ}
  (idx : Cell tm.toTM0ComputableAux ≃ Fin d)

def build (u : Data) (k : ℕ) :=
  outputs idx u k (limit u k) (tm.time.eval (limit u k))

theorem output (u : Data) (w : Bits (k+1)) :
    (build tm idx u k).outcome w = f (u,unpack w) := by
  let y := (u,unpack w)
  let L := limit u k
  let T := tm.time.eval L
  have h : (Machine.pair y).length ≤ L := by
    change (pairBits u (unpack w)).length ≤ limit u k
    rw [pairBits_length,limit]
    exact Nat.add_le_add_left (unpack_le w) _
  obtain ⟨q,k',b,p,hlt⟩ := tm.outputsFun y
  have v : MachineOutputsInTime tm.M (tapeSymbols (Machine.pair y))
      (tapeSymbols (write (f y))) T := ⟨q,k',b.trans (Machine.increasing _ h),p,hlt⟩
  have len := machineOutputs_output_length v
  exact Bus.exact_outcome _ _ _ (output_eq idx w u _ v h) (len.trans (by
    change (Machine.pair y).length + T ≤ L+T+1
    omega))

theorem size (u : Data) (k : ℕ) :
    (build tm idx u k).bank.n ≤ gateBound k d (limit u k) (tm.time.eval (limit u k)) :=
  output_size idx u k _ _

end Compiler

end FccHP.Source
