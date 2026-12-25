module

public import FccHP.RamOutput
public import NPComplete.CookLevin.Entry

/-! A polynomial-time single-tape machine computing any closed term that fits the scratch registers. -/
@[expose] public section
namespace FccHP.Machine
open Scan Format NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i n : ℕ} {σ τ υ : Store} {e ρ : Env} {x y : Term}

open NPComplete.CookLevin

def pair (x : Data × Data) := pairBits x.1 x.2
def producer (z : Term) := Program.seq (calcTerm z) output

theorem producer_free (z : Term) : ScanFree (producer z) := by
  refine ⟨⟨?_,scan_free _ _ _⟩,output_free⟩
  simp [prepare,ScanFree]

variable (z : Term) (hz : 6 + width z < 100)

include hz in
theorem produced (u a : Data) :
    let b := (budget z).eval (pairBits u a).length
    ProgramBoundedIn b (input u a) (producer z) ∧
    Published ((producer z).eval (input u a)) (answer z u a) ∧
    (encode (answer z u a)).length ≤ b := by
  obtain ⟨hc,hv,he⟩ := calc_ok z hz u a
  refine ⟨⟨hc,output_bound (by rwa [hv])⟩,?_,?_⟩
  · rw [producer,eval_seq,← hv]
    exact publish _
  rw [encode_length]
  omega

noncomputable def decider :=
  pairPreludeDecider (fun u : Data => u) (fun _ _ => False) (producer z) 0
    (fun n => (budget z).eval n) (budget z) (fun _ => le_rfl) (producer_free z)
    (fun u a => (produced z hz u a).1)
    (by
      intro u a
      change (producer z).eval (input u a) 0 = 1 ↔ False
      rw [(produced z hz u a).2.1.addr]
      decide)

noncomputable def machine :
    TM0ComputableInPolyTime pair encode (fun x => answer z x.1 x.2) :=
  TM0ComputableInPolyTime.of_forwardBitProducer (decider z hz) 8 (budget z)
    (fun x => by
      change (pairPreludeProg.seq (producer z)).eval (bitInputStore (pair x)) 0 = 8
      rw [eval_seq]
      exact (produced z hz x.1 x.2).2.1.addr)
    (fun x => by
      change (pairPreludeProg.seq (producer z)).eval (bitInputStore (pair x)) 1 = _
      rw [eval_seq]
      exact (produced z hz x.1 x.2).2.1.len)
    (fun x i h => by
      change (pairPreludeProg.seq (producer z)).eval (bitInputStore (pair x)) (8+i) = _
      rw [eval_seq]
      exact (produced z hz x.1 x.2).2.1.bits i h)
    (fun x => (produced z hz x.1 x.2).2.2)
    (fun _ => encode_ends _) (fun _ => by rw [encode_length]; omega)

end FccHP.Machine
